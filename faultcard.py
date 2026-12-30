#!/usr/bin/env python3
"""faultcard: run C and C++ with every check clang has, and say what went wrong on one short card.

    faultcard run a.c b.c [-- ARGS]     build with checks, run, print a card
    faultcard test a.c                  try the functions that have //@ contracts
    faultcard exec -- ./prog ARGS       run a program you built with `faultcard flags`
    faultcard read < report.txt         turn an existing sanitizer report into a card
    faultcard flags                     compiler flags for your own build system

Exit code: 0 nothing found, 1 a fault, 2 it could not be checked (build error, timeout, usage).
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

VERSION = "0.1.0"
SANITIZE = ["-g", "-O0", "-fno-omit-frame-pointer", "-fsanitize=address,undefined,float-divide-by-zero",
            "-fno-sanitize-recover=all"]
HARDEN_CXX = ["-D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_DEBUG"]
WARN = ["-Wall", "-Wextra", "-Wconditional-uninitialized", "-Wno-unused", "-Wno-unused-parameter"]
CXX_EXT = {".cc", ".cpp", ".cxx", ".mm", ".metal"}

# What each kind of fault means, and where its repair usually is.
KINDS = {
    "stack-buffer-overflow": ("past the end", "keep the index or the length below the size"),
    "heap-buffer-overflow": ("past the end", "allocate enough, or keep the index below the size"),
    "global-buffer-overflow": ("past the end", "keep the index or the length below the size"),
    "dynamic-stack-buffer-overflow": ("past the end", "allocate enough, or keep the index below the size"),
    "container-overflow": ("past the end of the container", "keep the index below size(); capacity() does not count"),
    "stack-buffer-underflow": ("before the start", "keep the index at 0 or above"),
    "heap-use-after-free": ("after it was freed", "free it after the last use, or do not keep the old pointer"),
    "stack-use-after-scope": ("after its block ended", "declare the variable outside the block"),
    "stack-use-after-return": ("after its function returned", "return a value or allocated memory, not a local's address"),
    "double-free": ("freed twice", "free it in one place, and set the pointer to NULL after"),
    "bad-free": ("freed memory that malloc did not return", "pass free() the exact pointer malloc returned"),
    "alloc-dealloc-mismatch": ("freed the wrong way", "pair malloc/free, new/delete and new[]/delete[]"),
    "stack-overflow": ("recursion never stops", "check the condition that ends the recursion"),
    "negative-size-param": ("negative length", "check the length before the call"),
    "param-overlap": ("source and target overlap", "use memmove, or separate buffers"),
    "allocation-size-too-big": ("absurd allocation size", "check the size: it may have wrapped around"),
    "null": ("used a null pointer", "check for NULL before this line, or find why it was not set"),
    "wild": ("used a pointer that points nowhere valid", "check that it was set, and not changed by a wrong write"),
    "leak": ("never freed", "free it when it is no longer needed"),
}


# clang's checks do not watch the wide-string functions of the C library. These copies are compiled with the checks.
WIDE = r"""
#include <stdarg.h>
#include <stdlib.h>
#include <wchar.h>
#define FC_FN static __attribute__((unused, noinline))
FC_FN wchar_t *fc_wmemcpy(wchar_t *d, const wchar_t *s, size_t n) { for (size_t i = 0; i < n; i++) d[i] = s[i]; return d; }
FC_FN wchar_t *fc_wmemmove(wchar_t *d, const wchar_t *s, size_t n) {
  if (d < s) for (size_t i = 0; i < n; i++) d[i] = s[i]; else while (n--) d[n] = s[n]; return d; }
FC_FN wchar_t *fc_wmemset(wchar_t *d, wchar_t c, size_t n) { for (size_t i = 0; i < n; i++) d[i] = c; return d; }
FC_FN size_t fc_wcslen(const wchar_t *s) { size_t n = 0; while (s[n]) n++; return n; }
FC_FN wchar_t *fc_wcscpy(wchar_t *d, const wchar_t *s) { size_t i = 0; do d[i] = s[i]; while (s[i++]); return d; }
FC_FN wchar_t *fc_wcsncpy(wchar_t *d, const wchar_t *s, size_t n) {
  size_t i = 0; for (; i < n && s[i]; i++) d[i] = s[i]; for (; i < n; i++) d[i] = 0; return d; }
FC_FN wchar_t *fc_wcscat(wchar_t *d, const wchar_t *s) { fc_wcscpy(d + fc_wcslen(d), s); return d; }
FC_FN wchar_t *fc_wcsncat(wchar_t *d, const wchar_t *s, size_t n) {
  size_t e = fc_wcslen(d), i = 0; for (; i < n && s[i]; i++) d[e + i] = s[i]; d[e + i] = 0; return d; }
FC_FN int fc_swprintf(wchar_t *d, size_t n, const wchar_t *f, ...) {
  wchar_t *t = (wchar_t *)malloc((n + 1) * sizeof(wchar_t)); va_list a; va_start(a, f);
  int r = vswprintf(t, n, f, a); va_end(a);
  for (size_t i = 0; n && i <= (r < 0 ? n - 1 : (size_t)r); i++) d[i] = t[i];
  free(t); return r; }
#define swprintf fc_swprintf
#define wmemcpy fc_wmemcpy
#define wmemmove fc_wmemmove
#define wmemset fc_wmemset
#define wcslen fc_wcslen
#define wcscpy fc_wcscpy
#define wcsncpy fc_wcsncpy
#define wcscat fc_wcscat
#define wcsncat fc_wcsncat
"""
# Lets the CPU compile the plain functions of a Metal shader, so that their arithmetic is checked too.
METAL_ON_CPU = r"""
#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
namespace metal { using namespace std; template <class T> T select(T a, T b, bool c) { return c ? b : a; }
template <class T> T saturate(T x) { return x < 0 ? T(0) : x > 1 ? T(1) : x; } }
using uint = unsigned int; using ushort = unsigned short; using uchar = unsigned char; using ulong = unsigned long;
#define kernel
#define device
#define constant const
#define thread
#define threadgroup
"""
STRICT = ["-fsanitize=implicit-signed-integer-truncation,implicit-unsigned-integer-truncation"]
FILL = {"0xbebebebebebebebe", "-1094795586", "-16706", "'\\xbe'", "3200171710", "-4702111234474983746"}  # ASan fills malloc with 0xbe


# ---------------------------------------------------------------- helpers

def sh(cmd, **kw):
    kw.setdefault("capture_output", True)
    kw.setdefault("text", True)
    kw.setdefault("errors", "replace")
    return subprocess.run(cmd, **kw)


def die(msg):
    print(f"faultcard: {msg}", file=sys.stderr)
    sys.exit(2)


def tool(name):
    path = shutil.which(name)
    if not path and sys.platform == "darwin":
        out = sh(["xcrun", "-f", name])
        path = out.stdout.strip() if out.returncode == 0 else None
    return path


def source_line(path, line):
    try:
        return Path(path).read_text(errors="replace").splitlines()[line - 1].strip()
    except (OSError, IndexError):
        return ""


class Sources:
    """The user's files. Reports may name a file by its path or only by its name."""

    def __init__(self, files=(), root=None):
        self.files = [Path(f).resolve() for f in files]
        self.root = Path(root or os.getcwd()).resolve()

    def find(self, name):
        if not name:
            return None
        p = Path(name)
        for f in self.files:
            if f == p or f.name == p.name:
                return f
        if p.is_absolute() and p.is_file():
            try:
                p.resolve().relative_to(self.root)
                return p.resolve()
            except ValueError:
                return None
        for near in {f.parent for f in self.files} | {self.root}:
            if (near / name).is_file():
                return (near / name).resolve()
        return None

    def show(self, path):
        try:
            return str(Path(path).relative_to(self.root))
        except ValueError:
            return Path(path).name


# ---------------------------------------------------------------- card

class Card(dict):
    ORDER = ("code", "what", "values", "input", "fix", "again")

    def text(self):
        where = self.get("where") or "?"
        fn = f" in {self['function']}" if self.get("function") else ""
        out = [f"{where}{fn}: {self['title']}"]
        out += [f"  {k:<7}{self[k]}" for k in self.ORDER if self.get(k)]
        return "\n".join(out)


FRAME = re.compile(r"^\s*#(\d+) 0x[0-9a-f]+ (?:in )?(.+?)(?: \(([^)]*)\))?$")
FILE_LINE = re.compile(r"^(.*?)\s+((?:/|\w|\.)[^\s:]*(?:\s[^\s:]+)*?\.\w+):(\d+)(?::\d+)?$")


def frames(lines):
    """Parse consecutive `#n` lines into (function, file, line)."""
    out = []
    for ln in lines:
        m = FRAME.match(ln)
        if not m:
            if out:
                break
            continue
        body = m[2]
        fl = FILE_LINE.match(body)
        fn = (fl[1] if fl else body).split("(")[0].split("+0x")[0].strip()
        out.append((fn, fl[2] if fl else None, int(fl[3]) if fl else None))
    return out


def first_user(fr, src):
    for fn, f, ln in fr:
        p = src.find(f)
        if p:
            return fn, p, ln
    return None


def at(user, src):
    return f"{src.show(user[1])}:{user[2]}" if user else None


def plural(n, word="byte"):
    return f"{n} {word}{'' if n == 1 else 's'}"


def parse_asan(text, src):
    m = re.search(r"ERROR: AddressSanitizer: (.+)", text)
    if not m:
        return None
    head, lines = m[1], text[m.start():].splitlines()
    main = frames(lines[1:])
    user = first_user(main, src)
    callee = main[0][0].removeprefix("fc_").removeprefix("__asan_") if main and user and main[0][0] != user[0] else None
    if callee and len(main) > 1 and main[1][0].startswith("fc_"):
        callee = main[1][0].removeprefix("fc_")
    card = Card(kind=head.split()[0], where=at(user, src), function=user and user[0])
    if user:
        card["_user"] = user
        card["code"] = source_line(user[1], user[2])

    if head.startswith("attempting double-free"):
        kind = "double-free"
    elif head.startswith("attempting free on address"):
        kind = "bad-free"
    elif "param-overlap" in head:
        kind = "param-overlap"
    elif head.split()[0] in ("SEGV", "BUS"):
        a = re.search(r"address (0x[0-9a-f]+)", head)
        near_zero = a and int(a[1], 16) < 4096
        kind = "null" if near_zero else "wild"
        if a:
            card["_address"] = int(a[1], 16)
    elif head.startswith("requested allocation size"):
        kind = "allocation-size-too-big"
    else:
        kind = head.split()[0].rstrip(":")
    card["kind"] = kind
    title, fix = KINDS.get(kind, (kind.replace("-", " "), ""))

    rw = re.search(r"^(READ|WRITE) of size (\d+)", text, re.M)
    size = int(rw[2]) if rw else None
    verb = rw[1].lower() if rw else "use"

    def section(marker):
        for i, ln in enumerate(lines):
            if re.search(marker, ln):
                return at(first_user(frames(lines[i + 1:]), src), src)
        return None

    made = section(r"allocated by thread|previously allocated")
    card["_made"] = made
    freed = section(r"^freed by thread")
    what, need = [], None

    heap = re.search(r"is located (\d+) bytes (after|before|inside of|to the right of|to the left of) (\d+)-byte region", text)
    glob = re.search(r"is located (\d+) bytes (after|before|inside of|to the right of|to the left of) global variable '([^']+)'"
                     r" defined in '([^']+)'.* of size (\d+)", text)
    objs = re.findall(r"^\s*\[(\d+), (\d+)\) '([^']+)'(?: \(line (\d+)\))?(.*)$", text, re.M)
    off = re.search(r"at offset (\d+) in frame", text)
    name = extent = gap = side = place = None
    if heap:
        gap, side, extent = int(heap[1]), heap[2], int(heap[3])
        name, place = "the block", made and f"allocated at {made}"
    elif glob:
        gap, side, name, extent = int(glob[1]), glob[2], glob[3], int(glob[5])
        gf = re.match(r"(.*?):(\d+)", glob[4])
        place = gf and f"defined at {Path(gf[1]).name}:{gf[2]}"
    elif objs and off:
        hit = next((o for o in objs if "<==" in o[4]), objs[0])
        lo, hi, name, o = int(hit[0]), int(hit[1]), hit[2], int(off[1])
        extent = hi - lo
        side, gap = ("after", o - hi) if o >= hi else ("before", lo - o) if o < lo else ("inside of", o - lo)
        place = f"line {hit[3]}" if hit[3] else None
    side = {"to the right of": "after", "to the left of": "before"}.get(side, side)

    ours = any(fn.startswith("fc_") for fn, _, _ in main[:2])
    if callee and not ours and objs and off and not heap and size is not None and size <= extent and side == "after":
        # ASan names the nearest variable. The copy would fit in it, so the buffer is probably another one (alloca).
        card.update(title=f"{callee}() {verb}s outside its buffer", what=f"{callee}() {verb}s {plural(size)}; the first bad byte is next to '{name}'",
                    fix=fix)
        return card
    quoted = f"'{name}'" if name and name != "the block" else name
    if kind == "double-free":
        card["title"] = "freed twice"
        if freed:
            what.append(f"already freed at {freed}")
        if made:
            what.append(f"allocated at {made}")
    elif kind == "bad-free":
        card["title"] = title
        if quoted and side == "inside of":
            what.append(f"the pointer is {plural(gap)} inside {quoted}")
        if name and name != "the block":
            what.append(f"{quoted} is not from malloc")
            fix = "do not free it; only free what malloc returned"
        elif place:
            what.append(place)
    elif kind in ("null", "wild", "stack-overflow", "allocation-size-too-big", "negative-size-param",
                  "param-overlap", "alloc-dealloc-mismatch"):
        card["title"] = title
        if kind == "alloc-dealloc-mismatch":
            mm = re.search(r"\((.+?) vs (.+?)\)", head)
            if mm:
                what.append(f"made with {mm[1]}, freed with {mm[2]}")
        elif kind == "allocation-size-too-big":
            a = re.search(r"size (0x[0-9a-f]+)", head)
            if a:
                what.append(f"asked for {int(a[1], 16)} bytes")
        elif kind == "negative-size-param":
            a = re.search(r"\(size=(-?\d+)\)", text)
            if a:
                what.append(f"length is {a[1]}")
    else:
        target = quoted or "memory"
        if side == "before":
            title, fix = "before the start", KINDS["stack-buffer-underflow"][1]
        card["title"] = f"{verb} {title}" if "container" in title or not quoted else (
            f"{verb} {title} of {quoted}" if title in ("past the end", "before the start") else f"{verb} of {quoted} {title}")
        if size is not None:
            by = f"{callee}() " if callee else ""
            what.append(f"{by}{verb}s {plural(size)}")
        if extent is not None:
            what.append(f"{target} has {plural(extent)}" + (f" ({place})" if place else ""))
            if side == "after" and title == "past the end":
                start = extent + gap if not callee else 0
                need = (start + size) if size is not None else None
                if callee and size is not None and size <= extent:
                    need = extent + gap + 1
                if need and need > extent:
                    fix = f"needs at least {plural(need)}, has {extent}: " + fix
        if freed:
            what.append(f"freed at {freed}")
    card["what"] = "; ".join(what)
    card["fix"] = fix
    return card


def parse_ubsan(text, src):
    m = re.search(r"^(.+?):(\d+):(\d+): runtime error: (.+)$", text, re.M)
    if not m:
        return None
    p, msg = src.find(m[1]) or Path(m[1]), m[4]
    card = Card(kind="undefined", where=f"{src.show(p)}:{m[2]}", title=msg, code=source_line(p, int(m[2])))
    card["_user"] = (None, p, int(m[2]))
    o = re.match(r"signed integer overflow: (.+?) cannot be represented in type '(.+?)'", msg)
    ix = re.match(r"index (-?\d+) out of bounds for type '(.+?)\[(\d+)\]'", msg)
    if o:
        card.update(kind="integer-overflow", title="number does not fit its type", what=f"{o[1]} does not fit in {o[2]}",
                    fix="check the range before the calculation, or calculate in a wider type")
    elif "negation of" in msg:
        card.update(kind="integer-overflow", title="number does not fit its type", what=msg,
                    fix="the smallest negative number has no positive twin: check for it first")
    elif ix:
        n = int(ix[3])
        card.update(kind="index-out-of-bounds", title="index outside the array",
                    what=f"index is {ix[1]}; the array has {plural(n, 'element')}, so 0..{n - 1} is valid",
                    fix="keep the index at 0 or above" if int(ix[1]) < 0 else "keep the index below the size")
    elif "division by zero" in msg:
        card.update(kind="division-by-zero", title="division by zero", fix="check the divisor before dividing")
    elif "null pointer" in msg:
        card.update(kind="null", title=KINDS["null"][0], what=msg, fix=KINDS["null"][1])
    elif "shift" in msg:
        card.update(kind="bad-shift", title="shift that C does not define", what=msg,
                    fix="shift by 0..width-1, and shift unsigned numbers")
    elif "misaligned" in msg and "0xbebebebe" not in msg:
        card.update(kind="misaligned", title="address is not aligned for this type", what=msg,
                    fix="copy with memcpy instead of casting the pointer")
    elif "implicit conversion" in msg:
        v = re.search(r"of value (-?\d+)", msg)
        t = re.findall(r"type '(.+?)'", msg)
        g = re.search(r"changed the value to (-?\d+)", msg)
        card.update(kind="conversion", title="number does not fit its type",
                    what=f"{v[1]} became {g[1]} in {t[-1]}" if v and g and t else msg, fix="check the range before storing it, or use a wider type")
    elif "misaligned" in msg and "0xbebebebe" in msg:
        card.update(kind="uninitialized", title="used a pointer that was never set", what="memory from malloc or new is not zero",
                    fix="set the pointer before this line")
    elif "outside the range of representable" in msg:
        card.update(kind="conversion", title="number does not fit its type", what=msg, fix="check the range before converting")
    elif "end of a value-returning function" in msg:
        card.update(kind="missing-return", title="the function ends without a return", fix="return a value on every path")
    elif "not a valid value for type" in msg:
        card.update(kind="uninitialized", title="the variable holds a value its type does not allow", what=msg,
                    fix="set the variable before reading it")
    else:
        card["fix"] = "this is undefined in C: any result is possible"
    return card


def parse_metal(text, src):
    """Reports of Metal's own checks: a shader that leaves its buffer, or a wrong call to Metal."""
    out = []
    for block in re.split(r"(?=Invalid Metal usage: )", text)[1:]:
        m = re.match(r"Invalid Metal usage: (.+?)(?:, executing (\w+) function: \"(.*?)\")?\s*$", block, re.M)
        fr = re.search(r"frame #0: (.+?)(?:\(\))? - (.+?):(\d+)(?::\d+)?\s*$", block, re.M)
        buf = re.search(r"^MTLBuffer: (.+?), length:(\d+)", block, re.M)
        off = re.search(r"at offset (\d+)", m[1]) if m else None
        if not m:
            continue
        card = Card(kind="gpu", title=m[1], function=(fr and fr[1]) or m[3])
        if fr:
            p = src.find(fr[2])
            card["where"] = f"{src.show(p) if p else 'shader source'}:{fr[3]}"
            card["code"] = source_line(p, int(fr[3])) if p else None
        if buf and off and re.search(r"Invalid (load|store)", m[1]):
            name = "a buffer without a label" if "null" in buf[1] else f"'{buf[1]}'"
            n, o = int(buf[2]), int(off[1])
            card.update(kind="gpu-buffer-overflow", title=f"shader {'reads' if 'load' in m[1] else 'writes'} past the end of {name}",
                        what=f"at byte {o}; the buffer has {plural(n)}, so 0..{n - 1} is valid",
                        fix="keep the index below the number of elements, or make the buffer larger")
        if (card.get("where"), card["title"]) not in [(c.get("where"), c["title"]) for c in out]:
            out.append(card)
    if not out:
        m = re.search(r"^(?:.*?: )?(.*?):?\d*: failed assertion [`'](.+?)'?$", text, re.M | re.S) if "failed assertion" in text else None
        if m:
            return Card(kind="gpu-api", title="wrong call to Metal", what=" ".join(m[2].split())[:300], fix="change this call; Metal's message names the rule")
        return None
    if len(out) > 1:
        out[0]["what"] = (out[0].get("what") or "") + f"; {plural(len(out) - 1, 'more shader fault')}"
    return out[0]


def parse_other(text, src, code):
    m = re.search(r"^(.+?):(\d+): libc\+\+ Hardening assertion (.+?) failed: (.+)$", text, re.M)
    if m:
        return Card(kind="library-check", title=m[4].strip(), what=f"the library expected {m[3]}",
                    fix="check this condition before the call")
    m = re.search(r"Assertion failed: \((.+?)\), function (\S+), file (.+?), line (\d+)", text)
    if m:
        p = src.find(m[3]) or Path(m[3])
        return Card(kind="assert", where=f"{src.show(p)}:{m[4]}", function=m[2].rstrip(","), title="assert is false",
                    code=m[1], fix="find which value is wrong; the assert only reports it", _user=(m[2], p, int(m[4])))
    m = re.search(r"terminating due to uncaught exception(.*)", text)
    if m:
        return Card(kind="exception", title="exception that nobody caught", what=m[1].strip(" :"),
                    fix="catch it, or prevent the case that throws")
    if code is not None and code < 0:
        try:
            sig = signal.Signals(-code).name
        except ValueError:
            sig = f"signal {-code}"
        return Card(kind="crash", title=f"stopped by {sig}")
    return None


# ---------------------------------------------------------------- values at the moment of the fault

LLDB = r'''
import lldb, json, os
def dump(debugger, command, result, internal):
    names = set(json.loads(os.environ["FAULTCARD_FILES"]))
    t = debugger.GetSelectedTarget().GetProcess().GetSelectedThread()
    out = None
    for f in t:
        le = f.GetLineEntry()
        if not le.IsValid() or le.GetFileSpec().GetFilename() not in names:
            continue
        line, vals = le.GetLine(), {}
        for v in f.GetVariables(True, True, False, True):
            d = v.GetDeclaration().GetLine()
            if d and d > line:
                continue
            text = v.GetSummary() or v.GetValue()
            if text is None and v.GetNumChildren():
                kids = [v.GetChildAtIndex(i).GetValue() for i in range(min(8, v.GetNumChildren()))]
                if all(k is not None for k in kids):
                    text = "{" + ", ".join(kids) + (", ..." if v.GetNumChildren() > 8 else "") + "}"
            vals[v.GetName()] = text
        out = {"function": f.GetFunctionName(), "file": le.GetFileSpec().fullpath, "line": line, "vars": vals}
        break
    print("FAULTCARD" + json.dumps(out))
def __lldb_init_module(debugger, d):
    debugger.HandleCommand("command script add -o -f %s.dump faultcard_dump" % __name__)
'''


def values(cmd, src, stdin, env, timeout):
    lldb = tool("lldb")
    if not lldb or not src.files:
        return None
    with tempfile.TemporaryDirectory() as d:
        script = Path(d, "faultcard_lldb.py")
        script.write_text(LLDB)
        inp = Path(d, "stdin")
        inp.write_text(stdin or "")
        e = dict(os.environ, FAULTCARD_FILES=json.dumps([f.name for f in src.files]))
        setenv = " ".join(shlex.quote(f"{k}={v}") for k, v in env.items())
        try:
            r = sh([lldb, "-x", "-b", "-o", f"command script import {shlex.quote(str(script))}",
                    "-o", f"settings set target.env-vars {setenv}",
                    "-o", f"process launch -i {shlex.quote(str(inp))} -o /dev/null -e /dev/null",
                    "-o", "faultcard_dump", "-k", "faultcard_dump", "--", *cmd], env=e, timeout=timeout,
                   stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            return None
    m = re.search(r"^FAULTCARD(\{.*)$", r.stdout, re.M)
    return json.loads(m[1]) if m else None


def add_values(card, got, src):
    if not got:
        return
    p = src.find(got["file"])
    if not card.get("where") and p:
        card["where"] = f"{src.show(p)}:{got['line']}"
        card["code"] = source_line(p, got["line"])
        card["_user"] = (got["function"], p, got["line"])
    card.setdefault("function", None)
    fn = (got.get("function") or "").split("(")[0]
    same = card.get("_user") and p == card["_user"][1]
    if not same:
        return
    card["function"] = card["function"] or fn
    line = context(card)
    seen = [(k, v) for k, v in got["vars"].items() if v is not None and re.search(rf"\b{re.escape(k)}\b", line)]
    card["_vars"] = dict(seen)
    shown = []
    for k, v in seen:
        if v in FILL or v.startswith('"\\xbe\\xbe'):
            shown.append(f"{k}=(never set)")
        elif re.fullmatch(r"0x0*", v):
            shown.append(f"{k}=NULL")
        elif re.match(r"0x[0-9a-f]{8,}$", v):
            continue
        else:
            shown.append(f"{k}={v if len(v) <= 60 else v[:57] + '...'}")
    if shown:
        card["values"] = ", ".join(shown[:8])


def context(card, back=6):
    """The faulty line and the loop or condition that leads to it."""
    _, p, ln = card["_user"]
    try:
        lines = Path(p).read_text(errors="replace").splitlines()
    except OSError:
        return card.get("code") or ""
    near = [x for x in lines[max(0, ln - 1 - back):ln - 1] if re.search(r"\b(for|while)\b", x)]
    return "\n".join(near + [lines[ln - 1] if ln <= len(lines) else ""])


def made_line(card):
    name, _, ln = card["_made"].rpartition(":")
    return source_line(name, int(ln)) or source_line(Path(card["_user"][1]).parent / Path(name).name, int(ln))


def sharpen(card):
    """Turn the general advice into one about this line, when the evidence is there."""
    if not card.get("_user"):
        return
    code, near, vals = card.get("code") or "", context(card), card.get("_vars", {})
    zero = [k for k, v in vals.items() if re.fullmatch(r"0x0*", v) and re.search(rf"\b{re.escape(k)}\b", code)]
    if card["kind"] == "null" and zero:
        card["title"] = f"'{zero[0]}' is NULL here"
        card["fix"] = f"check {zero[0]} before this line, or find why it was not set"
    m = re.search(r"\b(?:free|delete)\b[\s\[\]]*\(?\s*(\w+)", code)
    if card["kind"] == "bad-free" and m and "inside" in (card.get("what") or ""):
        lines = Path(card["_user"][1]).read_text(errors="replace").splitlines()
        for i in range(card["_user"][2] - 1, max(0, card["_user"][2] - 60), -1):
            mv = re.search(rf"\b{m[1]}\s*(\+\+|--|[+-]=[^;]*)|(\+\+|--)\s*{m[1]}\b|\b{m[1]}\s*=\s*{m[1]}\s*[+-][^;]*", lines[i - 1])
            if mv:
                card["fix"] = f"`{mv[0].strip()}` on line {i} moved the pointer: keep the first value and free that"
                break
            if re.match(r"^\}", lines[i - 1]):
                break
    if card["kind"] == "division-by-zero":
        z = [k for k, v in vals.items() if re.fullmatch(r"-?0(\.0*)?", v) and re.search(rf"[/%]\s*\(?\w*\)?\s*{re.escape(k)}\b", code)]
        if z:
            card["fix"] = f"check that {z[0]} is not 0 before dividing"
    if "past the end" in card["title"] or card["kind"] == "index-out-of-bounds":
        m = re.search(r"\b(\w+)\s*<=\s*([\w.>()-]+)", near)
        if m and re.search(rf"\[[^\]]*\b{re.escape(m[1])}\b", code) and vals.get(m[1]) is not None \
                and vals.get(m[2], vals[m[1]]) == vals[m[1]]:
            card["fix"] = f"`{m[0]}` lets {m[1]} reach {vals[m[1]]}, one too far: use `{m[1]} < {m[2]}`"
        elif card.get("_made") and re.search(r"\balloc\w*\s*\(\s*strlen\s*\([^()]*\)\s*\)".replace("\\b", "", 1), made_line(card)):
            card["fix"] = "strlen does not count the final zero: allocate strlen(...) + 1"


# ---------------------------------------------------------------- build and run

def compiler(files):
    cxx = any(f.suffix in CXX_EXT for f in map(Path, files))
    cc = os.environ.get("CXX" if cxx else "CC") or tool("clang++" if cxx else "clang")
    if not cc:
        die("clang not found")
    return shlex.split(cc), cxx


def build(files, extra, out, warn=True, sanitize=True):
    cc, cxx = compiler(files)
    if sanitize and any(re.search(rb"\b(wcs|wmem|swprintf)\w*\s*\(", Path(f).read_bytes()) for f in files):
        shim = Path(tempfile.gettempdir(), f"faultcard-wide-{os.getuid()}-{VERSION}.h")
        if not shim.is_file() or shim.read_text() != WIDE:
            part = shim.with_suffix(f".{os.getpid()}-{id(files)}")
            part.write_text(WIDE)
            part.replace(shim)
        extra = ["-include", str(shim), *extra]
    cmd = cc + (SANITIZE if sanitize else ["-g", "-O0"]) + (HARDEN_CXX if cxx else []) + (WARN if warn else ["-w"])
    return sh(cmd + ["-fno-caret-diagnostics", "-fno-color-diagnostics", *map(str, files), *extra, "-o", str(out)])


DIAG = re.compile(r"^(.+?):(\d+):(\d+): (fatal error|error|warning): (.+?)(?: \[-W([^\]]+)\])?$", re.M)
CERTAIN = {"uninitialized", "return-stack-address", "format", "infinite-recursion", "unsequenced"}
MAYBE = {"sometimes-uninitialized", "conditional-uninitialized", "return-type", "array-bounds", "dangling", "dangling-gsl",
         "sizeof-pointer-memaccess", "shift-count-overflow", "division-by-zero", "fortify-source", "string-compare"}


def diagnostics(text, src):
    errors, warnings = [], []
    for m in DIAG.finditer(text):
        p = src.find(m[1]) or Path(m[1])
        c = Card(kind="build" if "error" in m[4] else m[6] or "warning", where=f"{src.show(p)}:{m[2]}",
                 title=m[5], code=source_line(p, int(m[2])))
        if "error" in m[4]:
            errors.append(c)
        elif m[6] in CERTAIN | MAYBE:
            c["_maybe"] = m[6] in MAYBE
            if "uninitialized" in m[6]:
                c["fix"] = "give the variable a value on every path before this line"
            warnings.append(c)
    return errors, warnings


def function_at(path, line):
    """The name on the nearest unindented line above that looks like the start of a function."""
    lines = Path(path).read_text(errors="replace").splitlines()
    for ln in reversed(lines[:line]):
        m = re.match(r"^[A-Za-z_][^;=]*?([~\w:]+)\s*\([^;]*$", ln)
        if m:
            return m[1]
    return None


def analyze(files, extra, src, leaks=False):
    """clang's path search: finds what one run may miss, such as reading a variable that was never set."""
    cc, _ = compiler(files)
    out = []
    for f in files:
        r = sh(cc + ["--analyze", "-Xclang", "-analyzer-output=text", "-Xclang",
                     "-analyzer-disable-checker=deadcode,security,optin,nullability", "-fno-caret-diagnostics",
                     "-fno-color-diagnostics", str(f), *[x for x in extra if not x.startswith("-l")]])
        for m in re.finditer(r"^(.+?):(\d+):\d+: warning: (.+?) \[([\w.,]+)\]$", r.stderr, re.M):
            p = src.find(m[1])
            if not p:
                continue
            fn = function_at(p, int(m[2]))
            if fn == "main" and "Address of stack memory" in m[3]:
                continue  # the program ends here, so nobody can use the address
            c = Card(_maybe=True, kind="analyzer:" + m[4], where=f"{src.show(p)}:{m[2]}", function=fn, title=m[3], code=source_line(p, int(m[2])))
            said = [("heap-use-after-free", r"after it is (freed|released)"), ("double-free", r"free released|freed twice"),
                    ("division-by-zero", r"division by zero"), ("null", r"null pointer"), ("bad-free", r"not the start|not allocated|offset by")]
            hit = next((k for k, rx in said if re.search(rx, m[3], re.I)), None)
            if hit:
                c.update(kind=hit, fix=KINDS.get(hit, ("", "check the divisor before dividing"))[1])
            elif re.search(r"uninitialized|garbage|undefined", m[3], re.I):
                c.update(kind="uninitialized", fix="give the variable a value on every path before this line")
            elif "leak" in m[3].lower():
                if not leaks:
                    continue
                c.update(kind="leak", fix=KINDS["leak"][1])
            out.append(c)
    return out


def run_env():
    return {"MTL_DEBUG_LAYER": "1", "MTL_SHADER_VALIDATION": "1", "MTL_SHADER_VALIDATION_REPORT_TO_STDERR": "1",  # GPU code on macOS
            "ASAN_OPTIONS": "abort_on_error=0:detect_stack_use_after_return=1:strict_string_checks=1:color=never"
                            ":alloc_dealloc_mismatch=1:allocator_may_return_null=0",
            "UBSAN_OPTIONS": "print_stacktrace=0:color=never", "MallocNanoZone": "0"}


def execute(cmd, src, stdin="", timeout=20, want_values=True):
    """Returns (card or None, raw output, timed out). `execute.code` keeps the exit code."""
    env = run_env()
    try:
        r = sh(cmd, input=stdin, env={**os.environ, **env}, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, "", True
    except OSError as e:
        die(f"cannot start {cmd[0]}: {e.strerror}")
    raw = r.stderr
    execute.code = r.returncode
    card = parse_asan(raw, src) or parse_ubsan(raw, src) or parse_metal(raw, src) or parse_other(raw, src, r.returncode)
    if card and want_values and not card["kind"].startswith("gpu"):
        env["ASAN_OPTIONS"] = env["ASAN_OPTIONS"].replace("abort_on_error=0", "abort_on_error=1")
        add_values(card, values(cmd, src, stdin, env, max(30, timeout)), src)
    if card:
        sharpen(card)
    return card, r.stdout + raw, False


def find_leaks(files, extra, src, args, stdin, timeout):
    """macOS has no leak check in clang, so ask the system's `leaks` about a plain build."""
    leaks = tool("leaks")
    if not leaks:
        return []
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d, "plain")
        if build(files, extra, exe, warn=False, sanitize=False).returncode:
            return []
        try:
            r = sh([leaks, "--atExit", "--", str(exe), *args], input=stdin, timeout=timeout,
                   env={**os.environ, "MallocStackLogging": "1"})
        except subprocess.TimeoutExpired:
            return []
    out = []
    for block in re.split(r"\n(?=STACK OF )", r.stdout)[1:]:
        n = re.match(r"STACK OF (\d+) INSTANCES? OF '(.+?)'", block)
        sizes = re.search(r"\((\d+(?:\.\d+)?\s*\w*)\)|<.*?> \[(\d+)\]", block)
        inner = None
        for m in re.finditer(r"^\d+\s+\S+\s+0x[0-9a-f]+ (.+?) \+ \d+\s+(?:\(?([\w.+-]+):(\d+)\)?)?\s*$", block, re.M):
            p = src.find(m[2]) if m[2] else None
            if p:
                inner = (m[1], p, int(m[3]))  # the list goes from main inwards
        if inner:
            size = sizes and (sizes[2] and f"{sizes[2]} bytes" or sizes[1])
            c = Card(kind="leak", where=at(inner, src), function=inner[0].split("(")[0], title="allocated here, never freed",
                     code=source_line(inner[1], inner[2]),
                     what=plural(int(n[1]), "block") + (f", {size}" if size else ""), fix=KINDS["leak"][1])
            if c["where"] not in {x["where"] for x in out}:
                out.append(c)
    return out


def find_unset(files, extra, args, stdin, timeout):
    """Run twice, with memory that was never set filled with zeros and then with a pattern. The output must not change."""
    with tempfile.TemporaryDirectory() as d:
        exes = []
        for fill in ("zero", "pattern"):
            exe = Path(d, fill)
            if build(files, [*extra, f"-ftrivial-auto-var-init={fill}"], exe, warn=False, sanitize=False).returncode:
                return None
            exes.append(exe)
        def go(exe, **env):
            try:
                r = sh([str(exe), *args], input=stdin, timeout=timeout, env={**os.environ, **env})
                return r.returncode, r.stdout
            except subprocess.TimeoutExpired:
                return "timeout", ""
        first = go(exes[0])
        if first != go(exes[0]):
            return None  # the output changes on its own (time, random numbers, addresses)
        for where, second in (("a local variable", go(exes[1])), ("memory from malloc or new", go(exes[0], MallocPreScribble="1", MallocScribble="1"))):
            if first != second:
                x, y = first[1].splitlines(), second[1].splitlines()
                i = next((i for i in range(max(len(x), len(y))) if x[i:i + 1] != y[i:i + 1]), None)
                what = f"exit code {first[0]} or {second[0]}" if i is None else \
                    f"output line {i + 1} is '{''.join(x[i:i + 1])[:40]}' or '{''.join(y[i:i + 1])[:40]}', by chance"
                return Card(kind="uninitialized", title=f"the result depends on {where} that was never set", what=what,
                            fix="give it a value before the first read")
    return None


# ---------------------------------------------------------------- contracts

CONTRACT = re.compile(r"((?:^[ \t]*//@.*\n)+)[ \t]*((?:[\w*]+[ \t*]+)+?)(\w+)[ \t]*\(([^)]*)\)\s*\{", re.M)
LENGTH = re.compile(r"^(n|m|sz|k)$|len|size|count|cnt|num|^n_|_n$", re.I)
INTS = {
    "int": (-2147483648, 2147483647), "signed": (-2147483648, 2147483647), "unsigned": (0, 4294967295),
    "unsigned int": (0, 4294967295), "short": (-32768, 32767), "unsigned short": (0, 65535),
    "char": (-128, 127), "signed char": (-128, 127), "unsigned char": (0, 255), "bool": (0, 1), "_Bool": (0, 1),
    "long": (-2**63, 2**63 - 1), "long long": (-2**63, 2**63 - 1), "unsigned long": (0, 2**64 - 1),
    "unsigned long long": (0, 2**64 - 1), "size_t": (0, 2**64 - 1), "ssize_t": (-2**63, 2**63 - 1),
    "uint": (0, 4294967295), "ushort": (0, 65535), "uchar": (0, 255), "ulong": (0, 2**64 - 1),
    "int8_t": (-128, 127), "uint8_t": (0, 255), "int16_t": (-32768, 32767), "uint16_t": (0, 65535),
    "int32_t": (-2147483648, 2147483647), "uint32_t": (0, 4294967295),
    "int64_t": (-2**63, 2**63 - 1), "uint64_t": (0, 2**64 - 1),
}


def split_args(s):
    s = s.strip()
    return [] if s in ("", "void") else [a.strip() for a in s.split(",")]


def parse_contracts(path):
    path = Path(path)
    text = path.read_text(errors="replace")
    out = []
    if path.suffix == ".metal":
        text = re.sub(r"\[\[.*?\]\]", "", text)
    for m in CONTRACT.finditer(text):
        req, ens, size = [], [], {}
        for ln in m[1].splitlines():
            w = ln.strip()[3:].strip().split(None, 1)
            if len(w) == 2 and w[0] in ("requires", "ensures", "size"):
                if w[0] == "size":
                    k, v = w[1].split("=", 1) if "=" in w[1] else (w[1], "")
                    size[k.strip()] = v.strip()
                else:
                    (req if w[0] == "requires" else ens).append(w[1].strip())
            else:
                die(f"{path}: cannot read contract '{ln.strip()}' (use requires, ensures or size)")
        params = []
        for a in split_args(m[4]):
            am = re.match(r"^(.*?)(\**)\s*(\w+)\s*(\[\d*\])?$", a.replace(" *", "*").replace("* ", "*").replace("&", " "))
            base = re.sub(r"\b(const|static|restrict|register|device|constant|thread|threadgroup)\b", "", am[1]).strip() if am else None
            if not am or base not in INTS or len(am[2]) > 1:
                params = None
                die(f"{path}: {m[3]}: cannot make values for '{a}' (whole numbers and pointers to them only)")
            params.append({"type": base, "name": am[3], "ptr": bool(am[2] or am[4])})
        line = text[:m.start(2)].count("\n") + 1
        names = {p["name"] for p in params}
        for i, p in enumerate(params):
            if p["ptr"]:
                nxt = params[i + 1] if i + 1 < len(params) else None
                p["len"] = size.get(p["name"]) or (nxt["name"] if nxt and not nxt["ptr"] and LENGTH.search(nxt["name"]) else "1")
                if not (p["len"].isdigit() or p["len"] in names):
                    die(f"{path}: {m[3]}: size of {p['name']} must be a number or a parameter")
        ret = re.sub(r"\b(const|static|inline|extern|kernel)\b", "", m[2]).strip()
        out.append({"name": m[3], "ret": ret, "params": params, "requires": req, "ensures": ens, "line": line,
                    "body": m[0]})
    return out


def interesting(t, for_len=False):
    lo, hi = INTS[t]
    if for_len:
        return [n for n in (0, 1, 2, 3, 5, 8, 16)]
    base = [0, 1, 2, 3, 5, 7, 8, 10, 25, 30, 64, 90, 99, 100, 101, 127, 128, 255, 256, 1000, 65535, 65536, hi - 1, hi]
    neg = [-1, -2, -30, -100, lo + 1, lo] if lo < 0 else []
    vals = []
    for v in sorted(base + neg, key=lambda v: (abs(v), v < 0)):
        if lo <= v <= hi and v not in vals:
            vals.append(v)
    return vals


def literal(v, t):
    if v == -2**63:
        return "(-9223372036854775807LL-1)"
    return f"{v}ULL" if v > 2**63 - 1 else f"{v}LL"


def harness(path, c):
    """A C program that calls one function with many inputs, smallest first, and stops at the first that fails."""
    P, lens = c["params"], {p["len"] for p in c["params"] if p["ptr"]}
    out = ["#define main faultcard_user_main"] + ([METAL_ON_CPU] if Path(path).suffix == ".metal" else [])
    out += [ f'#include "{path}"', "#undef main", "#include <stdio.h>",
           "#include <stdlib.h>", "#include <string.h>",
           "#ifdef __cplusplus", 'extern "C"', "#endif", "void __sanitizer_set_death_callback(void (*)(void));",
           "static char fc_case[4096];", "static unsigned long long fc_seed = 88172645463325252ULL;",
           "static unsigned long long fc_rand(void) { fc_seed ^= fc_seed << 13; fc_seed ^= fc_seed >> 7; "
           "fc_seed ^= fc_seed << 17; return fc_seed; }",
           'static void fc_died(void) { fprintf(stderr, "FCINPUT %s\\n", fc_case); }']
    loops, body, depth = [], [], 0
    for p in P:
        if not p["ptr"]:
            vals = interesting(p["type"], p["name"] in lens)
            out.append(f"static const long long fc_v_{p['name']}[] = {{{', '.join(literal(v, p['type']) for v in vals)}}};"
                       .replace("static const long long", "static const " + ("unsigned long long" if INTS[p["type"]][0] == 0 else "long long")))
            loops.append((p["name"], len(vals)))
    total = 1
    for _, n in loops:
        total *= n
    patterns = 24 if any(p["ptr"] for p in P) else 1
    out += ["int fc_one(unsigned long long k, int pat) {"]
    k = "k"
    for name, n in loops:
        t = next(p["type"] for p in P if p["name"] == name)
        body.append(f"  {t} {name} = ({t})fc_v_{name}[{k} % {n}]; k /= {n};")
    for p in P:
        if p["ptr"]:
            n, t = p["name"], p["type"]
            vals = interesting(t)
            body += [f"  size_t fc_n_{n} = (size_t)({p['len']});",
                     f"  {t} *{n} = ({t} *)malloc(fc_n_{n} * sizeof({t}) + (fc_n_{n} == 0));",
                     f"  static const {'unsigned long long' if INTS[t][0] == 0 else 'long long'} fc_p_{n}[] = {{{', '.join(literal(v, t) for v in vals)}}};",
                     f"  for (size_t i = 0; i < fc_n_{n}; i++) {n}[i] = ({t})(pat == 0 ? 0 : pat == 1 ? (long long)i : "
                     f"pat <= {len(vals)} ? fc_p_{n}[pat - 1] : fc_p_{n}[fc_rand() % {len(vals)}]);"]
    fmt = []
    body.append("  int fc_o = 0; (void)fc_o;")
    for i, p in enumerate(P):
        n, sep = p["name"], ", " if i else ""
        if p["ptr"]:
            body += [f'  fc_o += snprintf(fc_case + fc_o, sizeof fc_case - fc_o, "{sep}{n}={{");',
                     f'  for (size_t i = 0; i < fc_n_{n} && i < 16; i++) fc_o += snprintf(fc_case + fc_o, sizeof fc_case - fc_o, '
                     f'"%s%lld", i ? ", " : "", (long long){n}[i]);',
                     '  fc_o += snprintf(fc_case + fc_o, sizeof fc_case - fc_o, "}");']
        else:
            f = "%llu" if INTS[p["type"]][0] == 0 else "%lld"
            cast = "unsigned long long" if INTS[p["type"]][0] == 0 else "long long"
            body.append(f'  fc_o += snprintf(fc_case + fc_o, sizeof fc_case - fc_o, "{sep}{n}={f}", ({cast}){n});')
    free = " ".join(f"free({p['name']}); free(fc_old_{p['name']});" for p in P if p["ptr"])
    for r in c["requires"]:
        body.append(f"  if (!({old(r, P)})) {{ {' '.join('free(' + p['name'] + ');' for p in P if p['ptr'])} return 0; }}")
    for p in P:  # inputs as they were, for old(...) and for contracts on changed parameters
        n, t = p["name"], p["type"]
        if p["ptr"]:
            body += [f"  {t} *fc_old_{n} = ({t} *)malloc(fc_n_{n} * sizeof({t}) + 1); memcpy(fc_old_{n}, {n}, fc_n_{n} * sizeof({t})); (void)fc_old_{n};"]
        else:
            body += [f"  {t} fc_old_{n} = {n}; (void)fc_old_{n};"]
    call = f"{c['name']}({', '.join(p['name'] for p in P)})"
    has = c["ret"] != "void"
    body.append(f"  {c['ret']} result = {call}; (void)result;" if has else f"  {call};")
    for i, e in enumerate(c["ensures"]):
        show = f'fprintf(stderr, " result=%lld", (long long)result);' if has and c["ret"] in INTS else ""
        after = "".join(
            f' fprintf(stderr, " after:{p["name"]}={{"); for (size_t i = 0; i < fc_n_{p["name"]} && i < 16; i++) '
            f'fprintf(stderr, "%s%lld", i ? ", " : "", (long long){p["name"]}[i]); fprintf(stderr, "}}");'
            for p in P if p["ptr"])
        body.append(f'  if (!({old(e, P)})) {{ fprintf(stderr, "FCENSURES {i}"); {show}{after} fprintf(stderr, "\\n"); fc_died(); exit(77); }}')
    body.append(f"  {free} return 1;")
    out += body + ["}"]
    cap = 200000
    out += ["int main(void) {", "  __sanitizer_set_death_callback(fc_died);", "  unsigned long long ran = 0;",
            f"  for (int pat = 0; pat < {patterns}; pat++)",
            f"    for (unsigned long long k = 0; k < {min(total, cap // patterns)}ULL; k++) "
            f"ran += fc_one({'k' if total <= cap // patterns else f'(k < {cap // patterns // 2} ? k : fc_rand() % {total}ULL)'}, pat);",
            '  printf("FCRAN %llu\\n", ran);', "  return 0;", "}"]
    return "\n".join(out) + "\n"


def old(expr, params):
    def sub(m):
        inner = m[1]
        for p in params:
            inner = re.sub(rf"\b{re.escape(p['name'])}\b", f"fc_old_{p['name']}", inner)
        return f"({inner})"
    return re.sub(r"\bold\(((?:[^()]|\([^()]*\))*)\)", sub, expr)


def test_file(path, extra, only, timeout, want_values):
    path = Path(path).resolve()
    src = Sources([path])
    cs = [c for c in parse_contracts(path) if not only or c["name"] in only]
    if not cs:
        die(f"{path.name}: no function with //@ contracts" + (f" named {', '.join(only)}" if only else ""))
    cards, notes, bad = [], [], False
    for c in cs:
        with tempfile.TemporaryDirectory() as d:
            h = Path(d, "faultcard_harness" + (".cpp" if path.suffix in CXX_EXT else ".c"))
            h.write_text(harness(path, c))
            if path.suffix == ".metal":
                Path(d, "metal_stdlib").write_text("")
                extra = [f"-I{d}", "-Wno-pragma-once-outside-header", *extra]
            exe = Path(d, "t")
            b = build([h], [f"-I{path.parent}", *extra], exe, warn=False)
            if b.returncode:
                errs, _ = diagnostics(b.stderr, src)
                bad = True
                for e in errs[:3]:
                    e["title"] = f"{c['name']}: {e['title']}"
                cards += errs[:3] or [Card(kind="build", title=b.stderr.strip()[-300:])]
                continue
            card, raw, late = execute([str(exe)], src, "", timeout, want_values)
            case = re.search(r"^FCINPUT (.*)$", raw, re.M)
            broken = re.search(r"^FCENSURES (\d+)(.*)$", raw, re.M)
            ran = re.search(r"^FCRAN (\d+)$", raw, re.M)
            if late:
                bad = True
                cards.append(Card(kind="timeout", where=f"{src.show(path)}:{c['line']}", function=c["name"],
                                  title=f"did not finish in {timeout} s", fix="check for a loop that never ends"))
                continue
            if broken:
                got = re.sub(r"after:", "", broken[2].strip())
                card = Card(kind="contract", where=f"{src.show(path)}:{c['line']}", function=c["name"],
                            title=f"breaks its promise: {c['ensures'][int(broken[1])]}", what=got and f"gave {got}")
            if card:
                card["function"] = card.get("function") or c["name"]
                card["input"] = f"{c['name']}({case[1]})" if case else None
                if case and "={}" in case[1]:
                    card["what"] = (card.get("what") or "").replace("the block has 1 byte", "the list is empty")
                    card["fix"] = (card.get("fix") or "").replace("needs at least 5 bytes, has 1: ", "")
                card["again"] = f"faultcard test {src.show(path)} -f {c['name']}"
                cards.append(card)
            elif ran and int(ran[1]) == 0:
                bad = True
                cards.append(Card(kind="not-tried", where=f"{src.show(path)}:{c['line']}", function=c["name"],
                                  title="no input meets its `requires`, so nothing was tried"))
            elif ran:
                notes.append(f"{c['name']} {ran[1]} inputs")
            else:
                bad = True
                cards.append(Card(kind="stopped", where=f"{src.show(path)}:{c['line']}", function=c["name"],
                                  title="the test ended early: the function may call exit()"))
    return cards, notes, bad


# ---------------------------------------------------------------- command line

def emit(cards, note, as_json, limit=5):
    clean = [Card({k: v for k, v in c.items() if not k.startswith("_") and v}) for c in cards]
    if as_json:
        print(json.dumps({"ok": not clean, "note": "" if clean else note, "faults": clean}, ensure_ascii=False))
        return
    for c in clean[:limit]:
        print(c.text())
    if len(clean) > limit:
        print(f"... and {len(clean) - limit} more")
    if not clean:
        print(f"ok: {note}")


def clean_note():
    code = getattr(execute, "code", 0)
    return "this run had no fault" + (f"; the program returned exit code {code}" if code else "")


def cache_key(paths, *rest):
    h = hashlib.sha256(VERSION.encode() + Path(__file__).read_bytes())
    for p in paths:
        h.update(str(p).encode() + b"\0" + Path(p).read_bytes())
        for inc in re.findall(rb'^\s*#\s*include\s*"([^"]+)"', Path(p).read_bytes(), re.M):
            q = Path(p).parent / inc.decode(errors="replace")
            if q.is_file():
                h.update(q.read_bytes())
    h.update(json.dumps(rest, sort_keys=True).encode())
    return h.hexdigest()


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    tail = []
    if "--" in argv:
        i = argv.index("--")
        argv, tail = argv[:i], argv[i + 1:]
    ap = argparse.ArgumentParser(prog="faultcard", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--version", action="version", version=VERSION)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("run", "test", "exec", "read", "flags"):
        s = sub.add_parser(name)
        if name == "flags":
            continue
        s.add_argument("--json", action="store_true", help="print one JSON object")
        if name == "read":
            continue
        s.add_argument("--timeout", type=float, default=20)
        s.add_argument("--no-values", action="store_true", help="skip the debugger; faster, without variable values")
        if name in ("run", "exec"):
            s.add_argument("--stdin", default="", help="text for the program's input")
        if name in ("run", "test"):
            s.add_argument("files", nargs="+")
            for f in ("-I", "-D", "-l", "-L"):
                s.add_argument(f, action="append", default=[], dest="opt_" + f[1:])
            s.add_argument("--cflags", default="", help="more compiler flags, in one string")
        if name == "run":
            s.add_argument("--deep", action="store_true",
                           help="also look for leaks and for memory that was never set; runs the program a few more times")
            s.add_argument("--strict", action="store_true", help="also stop when storing a number changes it (common in correct code)")
            s.add_argument("--guess", action="store_true",
                           help="also print what clang suspects without having seen it happen; about a quarter is wrong")
        if name == "test":
            s.add_argument("-f", "--function", action="append", default=[])
            s.add_argument("--fresh", action="store_true", help="do not reuse an earlier result")
    a = ap.parse_args(argv)

    if a.cmd == "flags":
        print(" ".join(SANITIZE))
        return 0
    if a.cmd == "read":
        text = sys.stdin.read()
        src = Sources()
        card = parse_asan(text, src) or parse_ubsan(text, src) or parse_metal(text, src) or parse_other(text, src, None)
        if not card:
            die("no sanitizer report in the input")
        sharpen(card)
        emit([card], "", a.json)
        return 1
    if a.cmd == "exec":
        if not tail:
            die("usage: faultcard exec -- ./program [args]")
        root = Path.cwd()
        src = Sources([p for p in itertools.islice((q for q in root.rglob("*") if q.suffix in
                      {".c", ".h", ".hpp", ".m"} | CXX_EXT), 5000)], root)
        card, _, late = execute(tail, src, a.stdin, a.timeout, not a.no_values)
        if late:
            die(f"did not finish in {a.timeout:g} s")
        emit([card] if card else [], clean_note(), a.json)
        return 1 if card else 0

    files = [Path(f) for f in a.files]
    for f in files:
        if not f.is_file():
            die(f"no such file: {f}")
        if f.suffix == ".metal" and a.cmd == "run":
            die("a shader cannot run by itself: use `test` for its functions, or `run` the program that starts it")
    extra = [f"-{k}{v}" for k in "IDLl" for v in getattr(a, "opt_" + k)] + shlex.split(a.cflags)

    if a.cmd == "test":
        cards, notes, bad = [], [], False
        store = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "faultcard"
        for f in files:
            key = store / cache_key([f.resolve()], extra, a.function, a.timeout)
            if key.is_file() and not a.fresh:
                notes.append(key.read_text() + " (same as last time)")
                continue
            c, n, b = test_file(f, extra, a.function, a.timeout, not a.no_values)
            cards, bad = cards + c, bad or b
            notes += n
            if not c:
                store.mkdir(parents=True, exist_ok=True)
                key.write_text(", ".join(n))
        emit(cards, "; ".join(notes) + " (tried, not proved)", a.json)
        return 2 if bad and not any(c["kind"] not in ("build", "timeout", "stopped", "not-tried") for c in cards) else 1 if cards else 0

    src = Sources(files)
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d, "program")
        b = build(files, extra + (STRICT if a.strict else []), exe)
        errors, warnings = diagnostics(b.stderr, src)
        if b.returncode:
            emit(errors or [Card(kind="build", title=b.stderr.strip()[-400:])], "", a.json, limit=3)
            return 2
        card, _, late = execute([str(exe), *tail], src, a.stdin, a.timeout, not a.no_values)
        cards = [card] if card else []
        seen = {c.get("where") for c in cards}
        if not card or card["kind"] in ("wild", "crash"):
            more = warnings + (analyze(files, extra, src, a.deep) if a.guess else [])
            for c in more:
                if c["where"] not in seen and (a.guess or not c.get("_maybe")):
                    seen.add(c["where"])
                    if c["_maybe"]:
                        c["title"] = "maybe: " + c["title"]
                    cards.append(c)
        if a.deep and not card and not late:
            if not any("uninitialized" in c["kind"] for c in cards):
                cards += filter(None, [find_unset(files, extra, tail, a.stdin, a.timeout)])
            leaks = find_leaks(files, extra, src, tail, a.stdin, a.timeout)
            if leaks:  # these name the line that allocated; the analyzer only guesses
                cards = [c for c in cards if c["kind"] != "leak"] + leaks
        if late:
            cards.append(Card(kind="timeout", title=f"did not finish in {a.timeout:g} s", fix="check for a loop that never ends"))
        emit(cards, clean_note(), a.json)
        return 2 if late and len(cards) == 1 else 1 if cards else 0


if __name__ == "__main__":
    sys.exit(main())
