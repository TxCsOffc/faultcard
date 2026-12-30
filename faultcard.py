#!/usr/bin/env python3
"""faultcard: run code with every check its language has, and say what went wrong on one short card.
C, C++, Objective-C, Swift, Python, JavaScript and TypeScript.

    faultcard run a.c b.c [-- ARGS]     build with checks, run, print a card
    faultcard run app.py                also .js .mjs .ts .swift
    faultcard test a.c                  try the functions that have //@ contracts (#@ in Python)
    faultcard exec -- ./prog ARGS       run a program you built with `faultcard flags`
    faultcard read < report.txt         turn an existing sanitizer report into a card
    faultcard flags                     compiler flags for your own build system
    faultcard map FILE|DIR              what is in the code, with line numbers, instead of reading it
    faultcard show FILE NAME [NAME..]   only these functions, or lines 10-40
    faultcard brief -- make test        run a command; repeats folded, the full log kept in a file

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

VERSION = "0.2.0"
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
    ORDER = ("code", "from", "what", "values", "input", "fix", "again")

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
    made_by = made
    for i, ln in enumerate(lines):  # an allocator of one's own: `return malloc(n);` says little, its caller says more
        if made and re.search(r"allocated by thread|previously allocated", ln):
            own = [(fn, p, n) for fn, p, n in ((fn, src.find(f), n) for fn, f, n in frames(lines[i + 1:])) if p]
            if len(own) > 1 and re.match(r"return\b", source_line(own[0][1], own[0][2])):
                made_by = f"{made}, called from {at(own[1], src)}"
            break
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
        name, place = "the block", made and f"allocated at {made_by}"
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
            what.append(f"allocated at {made_by}")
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
    out, why = None, ""
    for f in t:
        n = f.GetFunctionName() or ""
        if n.startswith("Swift runtime failure: "):
            why = n[23:]
            continue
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
        out = {"function": f.GetFunctionName(), "file": le.GetFileSpec().fullpath, "line": line, "vars": vals, "why": why}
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
    fn = fn.split(".")[-1] if p and p.suffix == ".swift" else fn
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
    execute.code, execute.runtime = r.returncode, ""
    card = parse_asan(raw, src) or parse_ubsan(raw, src) or parse_metal(raw, src) or parse_other(raw, src, r.returncode)
    if card and want_values and not card["kind"].startswith("gpu"):
        env["ASAN_OPTIONS"] = env["ASAN_OPTIONS"].replace("abort_on_error=0", "abort_on_error=1")
        got = values(cmd, src, stdin, env, max(30, timeout))
        execute.runtime = (got or {}).get("why") or ""
        add_values(card, got, src)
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


# ---------------------------------------------------------------- reading less: map, show, brief

LANG = {".c": "c", ".h": "c", ".cc": "c", ".cpp": "c", ".cxx": "c", ".hpp": "c", ".m": "c", ".mm": "c", ".metal": "c",
        ".hlsl": "c", ".glsl": "c", ".comp": "c", ".frag": "c", ".vert": "c", ".java": "c", ".rs": "rust",
        ".swift": "swift", ".js": "js", ".mjs": "js", ".cjs": "js", ".jsx": "js", ".ts": "js", ".tsx": "js", ".py": "py"}
CONTROL = {"if", "for", "while", "switch", "catch", "return", "do", "else", "sizeof", "defined", "guard", "match", "loop",
           "function", "with", "super", "await", "typeof", "new", "delete", "throw", "case", "in", "of", "unsafe"}


def blank(text, lang):
    """The same text with comments and strings turned into spaces, so that braces can be counted."""
    out, i, n = list(text), 0, len(text)

    def wipe(a, b):
        for j in range(a, min(b, n)):
            if out[j] != "\n":
                out[j] = " "

    def end_of(stop, a):
        while a < n and not text.startswith(stop, a):
            a += 2 if text[a] == "\\" else 1
        return a + len(stop)

    def template(a):  # a JavaScript `...${code}...`
        while a < n and text[a] != "`":
            if text[a] == "\\":
                a += 2
            elif text.startswith("${", a):
                depth, a = 1, a + 2
                while a < n and depth:
                    if text[a] == "`":
                        a = template(a + 1)
                        continue
                    depth += {"{": 1, "}": -1}.get(text[a], 0)
                    a += 1
            else:
                a += 1
        return a + 1

    last = ""  # the last visible character, to tell a JavaScript regular expression from a division
    while i < n:
        c, two = text[i], text[i:i + 2]
        j = None
        if two == "//":
            j = text.find("\n", i)
            j = n if j < 0 else j
        elif two == "/*":
            j, depth = i + 2, 1
            while j < n and depth:
                if text.startswith("*/", j):
                    depth, j = depth - 1, j + 2
                elif lang in ("rust", "swift") and text.startswith("/*", j):
                    depth, j = depth + 1, j + 2
                else:
                    j += 1
        elif lang == "swift" and text.startswith('"""', i):
            j = end_of('"""', i + 3)
        elif lang == "rust" and re.match(r'b?r#*"', text[i:i + 12]) and not (i and (text[i - 1].isalnum() or text[i - 1] == "_")):
            h = re.match(r'b?r(#*)"', text[i:i + 12])
            j = text.find('"' + h[1], i + h.end())
            j = n if j < 0 else j + 1 + len(h[1])
        elif lang == "c" and text.startswith('R"', i) and re.match(r'R"([^()\\\s]{0,16})\(', text[i:i + 24]):
            tag = re.match(r'R"([^()\\\s]{0,16})\(', text[i:i + 24])[1]
            j = text.find(f'){tag}"', i)
            j = n if j < 0 else j + len(tag) + 2
        elif c == '"':
            j = end_of('"', i + 1)
        elif c == "'" and lang == "js":
            j = end_of("'", i + 1)
        elif c == "'" and lang in ("c", "rust"):
            m = re.match(r"'(\\.[^']{0,8}|[^\\'\n])'", text[i:i + 14])
            j = i + m.end() if m else None
        elif c == "`" and lang == "js":
            j = template(i + 1)
        elif c == "/" and lang == "js" and (last in "(,=:[!&|?{};+\n" or last == "" or re.search(r"\breturn\s*$", text[max(0, i - 10):i])):
            m = re.match(r"/(?:\\.|\[(?:\\.|[^\]\\\n])*\]|[^/\\\n\[])+/[a-z]*", text[i:i + 2000])
            j = i + m.end() if m else None
        if j:
            wipe(i, j)
            i, last = j, last if two in ("//", "/*") else '"'
            continue
        if not c.isspace():
            last = c
        i += 1
    s = "".join(out)
    if lang == "c":  # keep one side of #if/#else, and no directives
        lines, skip = s.split("\n"), []
        cont = False
        for k, ln in enumerate(lines):
            d = re.match(r"\s*#\s*(\w+)", ln)
            if d and not cont:
                if d[1] in ("if", "ifdef", "ifndef"):
                    skip.append(False)
                elif d[1] in ("else", "elif") and skip:
                    skip[-1] = True
                elif d[1] == "endif" and skip:
                    skip.pop()
            hide = bool(d) or cont or any(skip)
            cont = (bool(d) or cont) and ln.rstrip().endswith("\\")
            if hide:
                lines[k] = " " * len(ln)
        s = "\n".join(lines)
    return s


def heading(h, lang, inside):
    """(kind, name, is it a container) for the text before a `{`, or None."""
    h = " ".join(h.split())
    if not h:
        return None
    if lang == "rust":
        h = re.sub(r"^(#!?\[[^\]]*\]\s*)+", "", h)
        m = re.search(r"\bfn (\w+)", h)
        if m:
            return "fn", m[1], False
        m = re.match(r"(?:pub(?:\([^)]*\))? |unsafe |default )*(struct|enum|union|trait|mod|impl|extern)\b\s*(.*)", h)
        if m:
            name = re.sub(r"^<.*?>\s*", "", m[2]) if m[1] == "impl" else (re.match(r"\w+", m[2]) or [""])[0]
            return m[1], name.split(" where ")[0], m[1] in ("impl", "trait", "mod")
        m = re.match(r"macro_rules!\s*(\w+)", h)
        return ("macro", m[1], False) if m else None
    if lang == "swift":
        m = re.search(r"\bfunc (\S+?)\s*[<(]", h)
        if m:
            return "func", m[1], False
        m = re.search(r"\b(class|struct|enum|extension|protocol|actor)\s+(?!func|var)([\w.]+)", h)
        if m:
            return m[1], m[2], True
        m = re.search(r"\b(init|deinit|subscript)\b", h)
        if m:
            return "func", m[1], False
        m = re.search(r"\bvar (\w+)\s*:\s*[^=]+$", h)
        return ("var", m[1], False) if m else None
    if lang == "js":
        m = re.search(r"\b(class|interface|enum|namespace)\s+(\w+)", h)
        if m:
            return m[1], m[2], True
        m = re.search(r"\bfunction\b\s*\*?\s*(\w+)", h) or \
            re.search(r"(?:^|[\s;,(])(?:const|let|var)\s+(\w+)\s*(?::[^=]+)?=\s*(?:async\s*)?(?:function\b|(?:\([^()]*(?:\([^()]*\)[^()]*)*\)|\w+)\s*(?::[^=]+)?=>$)", h) or \
            re.search(r"([\w$.]+)\s*[=:]\s*(?:async\s*)?(?:function\b\s*\*?\s*\(.*\)|(?:\([^()]*\)|\w+)\s*=>)$", h)
        if m and m[1] not in CONTROL:
            return "function", m[1], False
        m = re.match(r"^(?:.*[,;]\s*)?(?:static |async |get |set |public |private |protected |readonly |\*\s*)*([\w$#]+)\s*(?:<[^>]*>)?\((.*)\)\s*(?::.*)?$", h)
        if m and inside in ("class", "object") and m[1] not in CONTROL:
            return "method", m[1], False
        return None
    m = re.match(r"^[-+]\s*\([^)]*\)\s*(\w+)", h)
    if m:
        return "method", m[1], False
    if re.match(r'^extern\s*"?\s*"?$', h):
        return "extern", "C", True
    m = re.search(r"\b(struct|class|union|enum|namespace|interface)\s+(?:class\s+|struct\s+)?(?:\[\[.*?\]\]\s*)?([\w:]+)[^()=]*$", h) or \
        re.search(r"\b(struct|class)\s+([\w:]+)\s*(?:final\s*)?:\s*[^;]*$", h)
    if m:
        return m[1], m[2], m[1] != "enum"
    m = re.search(r"(~?[\w:]+|operator\s*\S+?)\s*\(", h)
    if m and m[1] not in CONTROL and "=" not in h[:m.start()].replace("operator=", "") and re.search(r"\)[^()]*(\([^()]*\)[^()]*)*$", h):
        if re.match(r"^[A-Z_0-9]+$", m[1]) and " " not in h[:m.start()].strip() and not h[:m.start()].strip():
            m2 = re.search(r"\)\s*(?:[\w*&\s]+?)?(\w+)\s*\([^()]*\)\s*$", h)
            return ("function", m2[1], False) if m2 else None
        return "function", m[1], False
    return None


def outline(path):
    """[(first line, last line, depth, kind, name, heading)] of everything that has a name and a body."""
    path = Path(path)
    lang = LANG.get(path.suffix.lower())
    text = path.read_text(errors="replace")
    if lang == "py":
        import ast
        items = []

        def walk(node, depth, prefix):
            for x in ast.iter_child_nodes(node):
                if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    a = min([x.lineno] + [d.lineno for d in x.decorator_list])
                    cls = isinstance(x, ast.ClassDef)
                    items.append((a, x.end_lineno, depth, "class" if cls else "def", prefix + x.name,
                                  " ".join(" ".join(rows[x.lineno - 1:max(x.lineno, x.body[0].lineno - 1)]).split()).split(": #")[0].rstrip(":")))
                    if cls or x.end_lineno - x.lineno > 80:
                        walk(x, depth + 1, prefix + x.name + ".")
                elif not isinstance(x, ast.expr):
                    walk(x, depth, prefix)
        rows = text.splitlines()
        try:
            walk(ast.parse(text), 0, "")
        except SyntaxError as e:
            die(f"{path}:{e.lineno}: {e.msg}")
        return sorted(items)
    if not lang:
        return []
    s = blank(text, lang)
    starts = [0] + [m.end() for m in re.finditer("\n", s)]
    import bisect
    line = lambda pos: bisect.bisect_right(starts, pos)
    items, stack, begin, paren = [], [], 0, 0
    for m in re.finditer(r"[{};()]", s):
        ch, pos = m[0], m.start()
        if ch in "()":
            paren += 1 if ch == "(" else -1
            continue
        if ch == ";":
            if paren <= 0:
                begin, paren = pos + 1, 0
            continue
        if ch == "{":
            raw = s[begin:pos]
            if paren > 0 and re.search(r"[=(,:\[]\s*$", raw):  # a value among the parameters, not a body
                stack.append({"kind": "object", "got": None, "resume": begin, "paren": paren})
                begin, paren = pos + 1, 0
                continue
            inside = stack[-1]["kind"] if stack else None
            got = heading(raw, lang, inside)
            a = begin + len(raw) - len(raw.lstrip())
            if got is None and lang == "js":
                got_kind = "object" if re.search(r"[=(:,\[]\s*$|\breturn\s*$|\bdefault\s*$", raw) else None
            else:
                got_kind = got[0] if got else None
            stack.append({"kind": got_kind, "got": got, "a": a, "pos": pos, "paren": paren, "len": len(items),
                          "head": " ".join(text[a:pos].split())})
            begin, paren = pos + 1, 0
        else:
            if not stack:
                begin = pos + 1
                continue
            top = stack.pop()
            if top["got"]:
                kind, name, container = top["got"]
                a, b = line(top["a"]), line(pos)
                named = [x["got"] for x in stack if x["got"]]
                deep = [x for x in stack if x["got"] and not x["got"][2]]
                if not deep or lang == "js":
                    prefix = ".".join(g[1] for g in named if g[2] and g[0] not in ("extern", "namespace", "mod"))
                    items.append((a, b, len(named), kind, f"{prefix}.{name}" if prefix else name, top["head"]))
            begin, paren = top.get("resume", pos + 1), top["paren"]
    items.sort(key=lambda x: (x[0], -x[1]))
    if lang == "js":  # functions inside a short function are its own business
        keep = []
        for it in items:
            outer = [o for o in keep if o[0] <= it[0] and it[1] <= o[1] and o is not it and o[3] in ("function", "method")]
            if not outer or outer[-1][1] - outer[-1][0] > 80:
                keep.append(it)
        items = keep
    return items


def cmd_map(paths, pattern, limit):
    files = []
    for p in map(Path, paths):
        if p.is_dir():
            skip = {"node_modules", "target", "build", "dist", "__pycache__", "Pods", "DerivedData"}
            files += [f for f in sorted(p.rglob("*")) if f.suffix.lower() in LANG and f.is_file()
                      and not any(x in skip or x.startswith(".") for x in f.relative_to(p).parts)]
        elif p.is_file():
            files.append(p)
        else:
            die(f"no such file: {p}")
    rx = re.compile(pattern, re.I) if pattern else None
    many, shown = len(files) > 6, 0
    for f in files:
        items = [i for i in outline(f) if not rx or rx.search(i[4])]
        if rx and not items:
            continue
        total = f.read_text(errors="replace").count("\n") + 1
        if many and not rx:
            names = [i[4] for i in items if i[2] == 0]
            print(f"{f} ({total}): " + ", ".join(names[:12]) + (f", +{len(names) - 12}" if len(names) > 12 else ""))
        else:
            print(f"{f} ({total} lines)")
            for a, b, depth, kind, name, head in items:
                sig = re.sub(r"^(pub(\([^)]*\))?|static|export|default|public|private|internal|final|override|inline|extern) ", "", head)
                print(f"{'  ' * min(depth, 3)} {a}-{b} {sig if len(sig) <= 100 else sig[:97] + '...'}")
        shown += 1
        if shown >= limit:
            print(f"... {len(files) - shown} more files; narrow it with -k NAME or a deeper folder")
            break
    if not shown:
        print("nothing found")
        return 1
    return 0


def cmd_show(path, wanted, numbers):
    path = Path(path)
    if not path.is_file():
        die(f"no such file: {path}")
    lines = path.read_text(errors="replace").splitlines()
    items, code = None, 0
    for w in wanted:
        r = re.fullmatch(r"(\d+)(?:-(\d+))?", w)
        if r:
            hits = [(int(r[1]), int(r[2] or r[1]), None)]
        else:
            items = outline(path) if items is None else items
            hits = [(a, b, n) for a, b, _, _, n, _ in items if n == w or n.split(".")[-1].split("::")[-1] == w] or \
                   [(a, b, n) for a, b, _, _, n, _ in items if w.lower() in n.lower()]
        if not hits:
            import difflib
            near = difflib.get_close_matches(w, [i[4].split(".")[-1] for i in items or []], 3, 0.5)
            print(f"{path}: no '{w}'" + (f"; close: {', '.join(near)}" if near else ""))
            code = 1
            continue
        if len(hits) > 4:
            print(f"{path}: {len(hits)} match '{w}': " + ", ".join(f"{n} {a}-{b}" for a, b, n in hits[:20]))
            continue
        for a, b, n in hits:
            while n and a > 1 and re.match(r"\s*(///?|//@|#@|#\[|@\w|\*|/\*\*?|#(?!\s*(if|el|end|inc|def|pra)))", lines[a - 2]):
                a -= 1  # the comments and attributes that belong to it
            b = min(b, len(lines))
            print(f"{path}:{a}-{b}")
            for i in range(a, b + 1):
                print(f"{i}\t{lines[i - 1]}" if numbers else lines[i - 1])
    return code


ALERT = re.compile(r"\b(error|errors|fail|failed|failure|fatal|panic|panicked|exception|assert\w*|traceback|undefined|denied|refused|abort\w*|segfault|cannot|warn|warning|froze|freeze|frozen|hang|hung|timeout|exceeded)\b", re.I)
CALM = re.compile(r"\b(0|no) (errors?|warnings?|fail\w*)\b", re.I)


def squeeze(text, keep):
    """The log with repeats folded: the first of each kind of line, how often it came, and the last one."""
    lines = [re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", x).split("\r")[-1].rstrip() for x in text.split("\n")]
    lines = [x for x in lines if x.strip()]
    groups, order = {}, []
    for i, ln in enumerate(lines):
        key = re.sub(r"0x[0-9a-fA-F]+|[0-9a-f]{8,}|\d+(\.\d+)?", "#", ln)
        if key not in groups:
            groups[key] = [i, 0, i]
            order.append(key)
        groups[key][1] += 1
        groups[key][2] = i
    rows = []
    for key in order:
        first, count, last = groups[key]
        rows.append((first, lines[first], count, lines[last] if count > 1 and lines[last] != lines[first] else None))
    cut = lambda x: x if len(x) <= 240 else x[:200] + f" ... ({len(x)} characters)"
    pick = set(range(len(rows)))
    if len(rows) > keep:
        loud = [i for i, r in enumerate(rows) if ALERT.search(r[1]) and not CALM.search(r[1])]
        tail = [i for i, r in enumerate(rows) if r[0] >= lines.__len__() - 8] or list(range(len(rows) - 8, len(rows)))
        pick = set(range(min(5, keep))) | set(tail[-8:])
        rare = sorted(loud, key=lambda i: (rows[i][2], -i))  # what came once says more than what came often, the end more than the start
        for i in rare + list(range(len(rows) - 1, -1, -1)):
            if len(pick) >= keep:
                break
            pick.add(i)
    out, prev = [], -1
    for i, (_, ln, count, last) in enumerate(rows):
        if i not in pick:
            continue
        if i - prev > 1:
            out.append(f"... {plural(i - prev - 1, 'line')} left out")
        prev = i
        out.append(cut(ln) + (f"   [x{count}]" if count > 1 else ""))
        if last:
            out.append("  last: " + cut(last))
    if prev < len(rows) - 1:
        out.append(f"... {plural(len(rows) - 1 - prev, 'line')} left out")
    return "\n".join(out), len(lines)


def cmd_brief(cmd, keep, timeout):
    if cmd:
        try:
            r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout or None,
                               stdin=subprocess.DEVNULL)
            text, code = r.stdout.decode(errors="replace"), r.returncode
        except subprocess.TimeoutExpired as e:
            text, code = (e.stdout or b"").decode(errors="replace") + f"\nfaultcard: stopped after {timeout:g} s", 124
        except OSError as e:
            die(f"cannot start {cmd[0]}: {e.strerror}")
    else:
        text, code = sys.stdin.buffer.read().decode(errors="replace"), 0
    short, n = squeeze(text, keep)
    note = ""
    if len(short) < len(text) - 200:
        d = Path(tempfile.gettempdir(), f"faultcard-logs-{os.getuid()}")
        d.mkdir(mode=0o700, exist_ok=True)
        f = d / (hashlib.sha256(text.encode()).hexdigest()[:12] + ".log")
        f.write_text(text)
        note = f"; all {plural(n, 'line')}: {f}"
    if short:
        print(short)
    if cmd or note:
        print(f"[exit code {code}{note}]" if cmd else f"[{note[2:]}]")
    return code


# ---------------------------------------------------------------- Python, JavaScript, Swift

PY_RUN = r'''
import json, os, re, runpy, signal, sys, threading
out, limit, root, target = sys.argv[1], float(sys.argv[2]), sys.argv[3], sys.argv[4]
sys.argv = sys.argv[4:]
sys.path[0] = os.path.dirname(os.path.abspath(target))
class Stuck(BaseException): pass
def mine(f):
    p = os.path.realpath(f.f_code.co_filename)
    return p.startswith(root + os.sep) and "site-packages" not in p and not p.endswith("faultcard_py.py")
def text(v):
    try:
        s = repr(v)
        if re.match(r"<[\w.<>]+ object at 0x", s) and hasattr(v, "__dict__"):
            s = type(v).__name__ + "(" + ", ".join(f"{k}={x!r}" for k, x in list(vars(v).items())[:6]) + ")"
        return (s if len(s) <= 80 else s[:77] + "...") + (f" (len {len(v)})" if hasattr(v, "__len__") and len(s) > 80 else "")
    except BaseException:
        return "?"
def save(kind, e, tb):
    frames = []
    while tb:
        frames.append((tb.tb_frame, tb.tb_lineno)); tb = tb.tb_next
    own = [x for x in frames if mine(x[0])]
    f, line = (own or frames or [(None, 0)])[-1]
    d = {"kind": type(e).__name__, "text": str(e), "stuck": kind == "stuck"}
    if isinstance(e, KeyError) and e.args: d["key"] = text(e.args[0])
    if isinstance(e, SyntaxError): d.update(file=e.filename, line=e.lineno, function=None, vars={})
    elif f is not None:
        names = {k: v for k, v in {**({} if f.f_code.co_name == "<module>" else {}), **f.f_locals}.items() if not k.startswith("__")}
        d.update(file=os.path.realpath(f.f_code.co_filename), line=line, function=f.f_code.co_name,
                 vars={k: text(v) for k, v in list(names.items())[:60] if not callable(v) and type(v).__name__ != "module"},
                 sizes={k: len(v) for k, v in names.items() if isinstance(v, (list, tuple, str, bytes, dict))},
                 none=[k for k, v in names.items() if v is None] + [f"{k}.{a}" for k, v in names.items() if not callable(v) and hasattr(v, "__dict__") for a, x in list(vars(v).items())[:60] if x is None],
                 ints={k: v for k, v in names.items() if type(v) is int and abs(v) < 2**60},
                 keys={k: [text(x) for x in list(v)[:12]] for k, v in names.items() if isinstance(v, dict)},
                 fields={k: [a for a in dir(v) if not a.startswith("__")][:80] for k, v in names.items() if hasattr(v, "__dict__") and not callable(v)},
                 called=[(os.path.realpath(x.f_code.co_filename), n) for x, n in own[-4:-1]])
        if len(frames) > 900: d["deep"] = len(frames)
    if not os.path.exists(out):
        with open(out, "w") as h: json.dump(d, h)
def ring(*a): raise Stuck(f"still running after {limit:g} s")
threading.excepthook = lambda a: save("thread", a.exc_value, a.exc_traceback)
if hasattr(signal, "setitimer"):
    signal.signal(signal.SIGALRM, ring); signal.setitimer(signal.ITIMER_REAL, limit)
try:
    runpy.run_path(target, run_name="__main__")
except SystemExit: raise
except Stuck as e: save("stuck", e, e.__traceback__); os._exit(1)
except BaseException as e:
    signal.setitimer(signal.ITIMER_REAL, 0) if hasattr(signal, "setitimer") else None
    save("error", e, e.__traceback__); sys.exit(1)
'''

JS_RUN = r'''
"use strict";
const fs = require("fs"), path = require("path"), url = require("url"), inspector = require("inspector");
const out = process.env.FAULTCARD_OUT, root = process.env.FAULTCARD_ROOT;
let last = null, saved = false;
const file = u => { try { return u.startsWith("file:") ? url.fileURLToPath(u) : u; } catch { return u; } };
const mine = f => f && f.startsWith(root + path.sep) && !f.includes("node_modules");
const s = new inspector.Session();
s.connect();
const scripts = new Map();
s.on("Debugger.scriptParsed", ({ params: p }) => scripts.set(p.scriptId, p.url));
s.on("Debugger.paused", ({ params: p }) => {
  try {
    const f = p.callFrames.find(f => mine(file(f.url || scripts.get(f.location.scriptId) || "")));
    if (!f) return;
    const vars = {}, sizes = {}, none = [], keys = {};
    for (const scope of f.scopeChain.filter(x => ["local", "block", "closure", "catch", "module", "script"].includes(x.type)).slice(0, 5))
      s.post("Runtime.getProperties", { objectId: scope.object.objectId, ownProperties: true, generatePreview: true }, (e, r) => {
        for (const v of (e ? [] : r.result)) {
          if (v.name in vars || !v.value || v.value.type === "function" || ["exports", "require", "module", "__filename", "__dirname"].includes(v.name)) continue;
          const o = v.value;
          let t = o.type === "undefined" ? "undefined" : o.type === "string" ? JSON.stringify(o.value) : o.unserializableValue || ("value" in o ? String(o.value) : null);
          if (t === null) {
            const pv = o.preview && o.preview.properties || [];
            const m = /\((\d+)\)$/.exec(o.description || "");
            if (o.subtype === "array") { sizes[v.name] = m ? +m[1] : pv.length; t = "[" + pv.slice(0, 8).map(x => x.type === "string" ? JSON.stringify(x.value) : x.value).join(", ") + (sizes[v.name] > 8 ? ", ..." : "") + "]"; }
            else { keys[v.name] = pv.map(x => x.name); t = pv.length ? "{" + pv.slice(0, 6).map(x => x.name + ": " + x.value).join(", ") + "}" : o.description || o.type; }
          }
          if (o.type === "undefined" || o.subtype === "null") none.push(v.name);
          vars[v.name] = t.length > 80 ? t.slice(0, 77) + "..." : t;
        }
      });
    last = { file: file(f.url || scripts.get(f.location.scriptId)), line: f.location.lineNumber + 1, function: f.functionName || null, vars, sizes, none, keys };
  } catch { }
});
s.post("Debugger.enable");
s.post("Debugger.setPauseOnExceptions", { state: "uncaught" });
process.on("uncaughtExceptionMonitor", (e) => {
  if (saved) return; saved = true;
  const d = { kind: e && e.name || "Error", text: String(e && e.message || e) };
  const at = String(e && e.stack || "").split("\n").map(l => /(?:at (.*?) \()?((?:file:\/\/)?\/[^:)]+):(\d+):\d+\)?$/.exec(l)).find(m => m && mine(file(m[2])));
  if (at) Object.assign(d, { file: file(at[2]), line: +at[3], function: at[1] ? at[1].replace(/^(Object|Module)\./, "") : null, vars: {}, sizes: {}, none: [], keys: {} });
  if (last && (!at || last.line === d.line)) Object.assign(d, last, { function: d.function || last.function });
  fs.writeFileSync(out, JSON.stringify(d));
});
'''

SCRIPT_EXT = {".py": "py", ".js": "js", ".mjs": "js", ".cjs": "js", ".ts": "js", ".mts": "js"}


def script_card(d, src):
    """A card from what the Python or JavaScript runner saved."""
    p = src.find(d.get("file")) or (Path(d["file"]) if d.get("file") else None)
    line = d.get("line") or 0
    code = source_line(p, line) if p else ""
    msg, kind = d["text"], d["kind"]
    fn = d.get("function")
    card = Card(kind=kind, where=p and f"{src.show(p)}:{line}", function=None if fn in (None, "<module>") else fn,
                title=f"{kind}: {msg}" if msg else kind, code=code)
    vals, sizes = d.get("vars", {}), d.get("sizes", {})
    if p:
        card["_user"] = (fn, p, line)
        near = context(card)
        seen = [(k, v) for k, v in vals.items() if re.search(rf"(?<![\w.]){re.escape(k)}\b", near)]
        seen.sort(key=lambda kv: not re.search(rf"(?<![\w.]){re.escape(kv[0])}\b", code))
        if seen:
            card["values"] = ", ".join(f"{k}={v}" for k, v in seen[:8])
    else:
        near = code
    if d.get("stuck"):
        card.update(kind="timeout", title=msg, fix="the values show where it was; check what should end this loop")
    elif kind == "IndexError":
        for name, idx in re.findall(r"(\w+)\[\s*(-?\w+(?:\s*[-+]\s*\w+)?)\s*\]", code):
            if name not in sizes:
                continue
            try:
                i = sum(int(a + (b if b.isdigit() else str(d["ints"][b]))) if not (b in d["ints"] and d["ints"][b] < 0) else (-1 if a == "-" else 1) * d["ints"][b]
                        for a, b in re.findall(r"([-+]?)\s*(\w+)", idx))
            except (KeyError, ValueError):
                continue
            n = sizes[name]
            if i >= n or i < -n:
                card.update(title="index outside the list", what=f"index is {i}; {name} has {plural(n, 'item')}" + (f", so 0..{n - 1} is valid" if n else ""),
                            fix="keep the index below the length" if n else f"{name} is empty: check that before this line")
                m = re.search(r"range\(([^()]*(?:\([^()]*\))?[^()]*)\+\s*1\s*\)", near) or re.search(r"\b\w+\s*<=\s*[\w.()]+", near)
                if m and n and i == n:
                    card["fix"] = f"`{m[0]}` goes one too far"
                break
    elif kind == "KeyError":
        keys = [k for ks in d.get("keys", {}).values() for k in ks]
        import difflib
        near_key = difflib.get_close_matches(d.get("key", ""), keys, 1, 0.6)
        card["title"] = f"no key {d.get('key', msg)}"
        used = [ks for n, ks in d.get("keys", {}).items() if re.search(rf"\b{re.escape(n)}\b", code)]
        if used:
            card["what"] = "it has " + (", ".join(used[0]) or "no keys")
        card["fix"] = f"did you mean {near_key[0]}?" if near_key else "use .get() with a default, or add the key first"
    elif kind == "ZeroDivisionError":
        z = [k for k, v in d.get("ints", {}).items() if v == 0 and re.search(rf"[/%]\s*\(?\s*{re.escape(k)}\b", code)]
        z += [f"len({k})" for k, v in sizes.items() if v == 0 and re.search(rf"[/%]\s*\(?\s*len\(\s*{re.escape(k)}\s*\)", code)]
        card.update(title="division by zero", fix=f"check that {z[0]} is not 0 before dividing" if z else "check the divisor before dividing")
    elif re.search(r"NoneType|of (undefined|null)\b|is not iterable|is (undefined|null)", msg):
        none = [k for k in d.get("none", []) if re.search(rf"(?<![\w.]){re.escape(k)}\b", code)]
        m = re.search(r"\(reading '(.+?)'\)", msg)
        if none:
            card["fix"] = f"{none[0]} is {'None' if 'NoneType' in msg else vals.get(none[0], 'undefined')}: find why it was not set, or check it before this line"
        elif m:
            e = re.search(rf"([\w$.\[\]()'\"]+?)[?!]?\.{re.escape(m[1])}\b", code)
            arr = e and re.fullmatch(r"(\w+)\[(\w+)\]", e[1])
            if arr and arr[1] in sizes and str(vals.get(arr[2], "")).lstrip("-").isdigit():
                n = sizes[arr[1]]
                card["what"] = f"{e[1]}: index is {vals[arr[2]]}; {arr[1]} has {plural(n, 'item')}" + (f", so 0..{n - 1} is valid" if n else "")
                lm = re.search(r"\b(\w+)\s*<=\s*([\w.]+)", near)
                card["fix"] = f"`{lm[0]}` goes one too far: use `{lm[1]} < {lm[2]}`" if lm and lm[1] == arr[2] else "keep the index below the length"
            elif e:
                card["fix"] = f"{e[1]} has no value here: find why, or check it before this line"
    elif kind == "TypeError" and any(re.search(rf"(?<![\w.]){re.escape(k)}\b", code) for k in d.get("none", [])):
        k = next(k for k in d["none"] if re.search(rf"(?<![\w.]){re.escape(k)}\b", code))
        word = "None" if p and p.suffix == ".py" else vals.get(k, "undefined")
        card["fix"] = f"{k} is {word}: find why it was not set, or check it before this line"
    elif kind == "AttributeError":
        m = re.search(r"has no attribute '(\w+)'", msg)
        import difflib
        have = [a for k, fs in d.get("fields", {}).items() if re.search(rf"\b{re.escape(k)}\.", code) for a in fs]
        close = difflib.get_close_matches(m[1], have, 1, 0.6) if m else []
        if close:
            card["fix"] = f"did you mean .{close[0]}?"
    elif kind == "RecursionError" or "call stack size" in msg:
        card.update(title="recursion never stops", fix=KINDS["stack-overflow"][1])
    elif kind in ("AssertionError", "AssertionError [ERR_ASSERTION]"):
        card.update(kind="assert", title="assert is false" + (f": {msg.splitlines()[0]}" if msg else ""),
                    fix="find which value is wrong; the assert only reports it")
    called = [(src.find(f), n) for f, n in d.get("called", [])]
    if called and card["kind"] not in ("timeout",) and not d.get("deep"):
        f, n = called[-1]
        if f:
            card["from"] = f"{src.show(f)}:{n}  {source_line(f, n)}"
    card["title"] = card["title"][:200]
    return card


def run_script(path, args, stdin, timeout):
    path = path.resolve()
    kind, root = SCRIPT_EXT[path.suffix], Path.cwd().resolve()
    if root not in path.parents:
        root = path.parent
    src = Sources([path], root)
    with tempfile.TemporaryDirectory() as d:
        out = Path(d, "fault.json")
        env = dict(os.environ)
        if kind == "py":
            exe = os.environ.get("PYTHON") or shutil.which("python3") or sys.executable
            hook = Path(d, "faultcard_py.py")
            hook.write_text(PY_RUN)
            cmd = [*shlex.split(exe), str(hook), str(out), str(timeout), str(root), str(path), *args]
        else:
            node = shutil.which("node") or die("node not found")
            hook = Path(d, "faultcard_js.cjs")
            hook.write_text(JS_RUN)
            env.update(FAULTCARD_OUT=str(out), FAULTCARD_ROOT=str(root))
            cmd = [node, "--no-warnings", "--require", str(hook), str(path), *args]
        try:
            r = sh(cmd, input=stdin, env=env, timeout=timeout + 5)
        except subprocess.TimeoutExpired:
            r = None
        saved = json.loads(out.read_text()) if out.is_file() else None
    if saved:
        return [script_card(saved, src)], False
    if r is None:
        return [Card(kind="timeout", where=src.show(path), title=f"did not finish in {timeout:g} s", fix="check for a loop that never ends")], True
    execute.code = r.returncode
    if r.returncode and kind == "js":  # the file did not even load
        m = re.search(r"^(/.+?|file:///.+?):(\d+)\n([\s\S]*?)\n\s*((?:\w*Error).*)$", r.stderr, re.M)
        if m:
            p = Path(m[1].removeprefix("file://"))
            return [Card(kind="build", where=f"{src.show(p)}:{m[2]}", title=m[4], code=source_line(p, int(m[2])))], False
    return [], False


SWIFT_FLAGS = ["-g", "-Onone", "-sanitize=address"]


def run_swift(files, extra, args, stdin, timeout, want_values):
    src = Sources(files)
    swiftc = tool("swiftc") or die("swiftc not found")
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d, "program")
        b = sh([swiftc, *SWIFT_FLAGS, *map(str, files), *extra, "-o", str(exe)])
        if b.returncode:
            errs, _ = diagnostics(b.stderr, src)
            return errs[:3] or [Card(kind="build", title=b.stderr.strip()[-400:])], 2
        card, raw, late = execute([str(exe), *args], src, stdin, timeout, want_values)
        if late:
            return [Card(kind="timeout", title=f"did not finish in {timeout:g} s", fix="check for a loop that never ends")], 2
        return ([swift_card(card, raw)] if card else []), 1 if card else 0


def swift_card(card, raw):
    m = re.search(r"Fatal error(?:: (.+))?$", raw, re.M)
    why = (m and m[1] or execute.runtime or "").strip()
    if not why:
        return card
    card.update(kind="swift-trap", title=why[0].lower() + why[1:])
    vals = card.get("_vars", {})
    code, near = card.get("code") or "", context(card) if card.get("_user") else ""
    if "Index out of range" in why:
        card["fix"] = "keep the index below count"
        lm = re.search(r"0\s*\.\.\.\s*([\w.]+)", near)
        if lm:
            card["fix"] = f"`{lm[0]}` includes {lm[1]} itself: use `0..<{lm[1]}`"
    elif "unexpectedly found nil" in why.lower():
        card["title"] = "used an optional that is nil"
        nil = [k for k, v in vals.items() if v == "nil" and re.search(rf"\b{re.escape(k)}\s*!", code)]
        card["fix"] = (f"{nil[0]} is nil: " if nil else "") + "use `if let` or `guard let` instead of `!`"
    elif "overflow" in why:
        card["title"] = "number does not fit its type"
        card["fix"] = "check the range first, or use &+ &- &* if it should wrap around"
    elif "ivision by zero" in why:
        card["fix"] = "check the divisor before dividing"
    return card


# contracts in Python, JavaScript and Swift

PY_TEST = r'''
import copy, itertools, json, os, re, signal, sys, time, typing, importlib.util
class Slow(BaseException): pass
def ring(*a): raise Slow()
clock = hasattr(signal, "setitimer")
if clock: signal.signal(signal.SIGALRM, ring)
def timed(f, *a):
    if clock: signal.setitimer(signal.ITIMER_REAL, 1)
    try: return f(*a)
    finally:
        if clock: signal.setitimer(signal.ITIMER_REAL, 0)
def size(v): return max([abs(v) if isinstance(v, (int, float)) else len(v) if isinstance(v, (str, bytes)) else max([len(v)] + [size(x) for x in v]) if isinstance(v, (list, tuple, set, frozenset, dict)) else 0])
out, limit, target, specs = sys.argv[1], float(sys.argv[2]), sys.argv[3], json.loads(sys.argv[4])
sys.path.insert(0, os.path.dirname(os.path.abspath(target)))
spec = importlib.util.spec_from_file_location("faultcard_target", target)
mod = importlib.util.module_from_spec(spec); sys.modules["faultcard_target"] = mod; spec.loader.exec_module(mod)
INT = [0, 1, -1, 2, 3, 5, 7, 8, 10, -10, 25, 64, 90, 99, 100, 101, 255, 256, 1000, -1000, 65536, 2**31, -2**31, 2**63]
STR = ["", "a", " ", "ab", "aa", "0", "A b", "abc", "-1", "\n", "é", "😀", "a" * 40]
def lists(v): return [[]] + [[x] for x in v[:8]] + [v[:2], v[1::-1], [v[1]] * 3, v[:5], v[4::-1], [v[2], v[1], v[2], v[0]], v[:12]]
def values(t):
    o, a = typing.get_origin(t), typing.get_args(t)
    if t is bool: return [False, True]
    if t is int: return INT
    if t is float: return [0.0, 1.0, -1.0, 0.5, 0.1, 2.0, 10.0, 99.99, 100.0, -0.5, 1e-9, 1e9, 1e300, float("inf")]
    if t is str: return STR
    if t is bytes: return [s.encode() for s in STR]
    if t is type(None): return [None]
    if o in (list, set, tuple, frozenset) or t in (list,):
        inner = lists(values(a[0]) if a else INT)
        return [o(x) if o and o is not list else x for x in inner]
    if o is dict: return [dict(zip(values(a[0]), values(a[1])[:n])) for n in (0, 1, 2, 5)]
    if o is typing.Union or type(t).__name__ == "UnionType": return [x for y in reversed(a) for x in values(y)]
    if o is typing.Literal: return list(a)
    raise TypeError(t)
def combos(vs):
    top = sum(len(v) - 1 for v in vs)
    for s in range(top + 1):
        def pick(i, left):
            if i == len(vs):
                if left == 0: yield ()
                return
            rest = sum(len(v) - 1 for v in vs[i + 1:])
            for k in range(max(0, left - rest), min(left, len(vs[i]) - 1) + 1):
                for r in pick(i + 1, left - k): yield (vs[i][k],) + r
        yield from pick(0, s)
result = {}
for c in specs:
    r = result[c["name"]] = {}
    f = mod
    for part in c["name"].split("."): f = getattr(f, part)
    hints = typing.get_type_hints(f); names = f.__code__.co_varnames[:f.__code__.co_argcount]
    try: vs = [values(hints[n]) for n in names]
    except (KeyError, TypeError) as e: r["skip"] = f"needs a type for {e}" if isinstance(e, KeyError) else f"cannot make values for {e}"; continue
    ran, stop, cap = 0, time.time() + limit / max(1, len(specs)), float("inf")
    env = dict(vars(mod)); env.setdefault("math", __import__("math"))
    for args in combos(vs):
        if ran >= 20000 or time.time() > stop: break
        big = max(map(size, args), default=0)
        if big >= cap: continue
        args = copy.deepcopy(args); ns = dict(zip(names, args))
        try:
            if not timed(lambda: all(eval(q, {**env, **ns}) for q in c["requires"])): continue
        except Slow: cap = max(big, 13); continue
        except Exception: continue
        was = copy.deepcopy(args); shown = ", ".join(f"{n}={v!r}" for n, v in zip(names, was))
        ran += 1
        try:
            got = timed(f, *args)
            if hasattr(got, "__next__"): got = timed(list, got)
        except BaseException as e:
            if type(e).__name__ in c["raises"]: continue
            if isinstance(e, (Slow, RecursionError, MemoryError, OverflowError)) and big > 100: cap = big; continue
            if isinstance(e, Slow): r.update(input=shown[:300], error="Timeout: still running after 1 s", line=c["line"]); break
            tb = e.__traceback__; line = c["line"]
            while tb:
                if os.path.realpath(tb.tb_frame.f_code.co_filename) == os.path.realpath(target): line = tb.tb_lineno
                tb = tb.tb_next
            r.update(input=shown[:300], error=f"{type(e).__name__}: {e}"[:200], line=line); break
        ns = {**{f"fc_old_{n}": v for n, v in zip(names, was)}, **dict(zip(names, args)), "result": got}
        bad = None
        for q in c["ensures"]:
            try: ok = timed(eval, q[1], {**env, **ns})
            except Slow: ok, cap = True, max(big, 13)
            except Exception as e: ok = False
            if not ok: bad = q[0]; break
        if bad: r.update(input=shown[:300], broke=bad, got=repr(got)[:120]); break
    r["ran"] = ran
json.dump(result, open(out, "w"))
'''

JS_TEST = r'''
"use strict";
const fs = require("fs"), path = require("path"), Module = require("module"), url = require("url"), vm = require("vm");
const go = new vm.Script("globalThis.__faultcard()");
const timed = f => { globalThis.__faultcard = f; return go.runInThisContext({ timeout: 1000 }); };
const slow = e => e && e.code === "ERR_SCRIPT_EXECUTION_TIMEOUT";
const size = v => typeof v === "number" ? Math.abs(v) : typeof v === "string" ? v.length : Array.isArray(v) ? Math.max(v.length, ...v.map(size)) : 0;
const [out, limit, target, raw] = process.argv.slice(2), specs = JSON.parse(raw);
const NUM = [0, 1, -1, 2, 3, 5, 0.5, 7, 8, 10, -10, 25, 90, 99, 100, 101, 0.1, 255, 256, 1000, 65536, 2 ** 31, 2 ** 53];
const STR = ["", "a", " ", "ab", "aa", "0", "A b", "abc", "-1", "\n", "é", "😀", "a".repeat(40)];
const lists = v => [[], ...v.slice(0, 8).map(x => [x]), v.slice(0, 2), v.slice(0, 2).reverse(), [v[1], v[1], v[1]].filter(x => x !== undefined), v.slice(0, 5), v.slice(0, 5).reverse(), v.slice(0, 12)];
function values(t) {
  t = t.trim().replace(/^\((.*)\)$/, "$1");
  if (/\|/.test(t) && !/[<{]/.test(t)) return t.split("|").reverse().flatMap(values);
  if (t.endsWith("[]")) return lists(values(t.slice(0, -2)));
  const a = /^(?:Readonly)?Array<(.+)>$/.exec(t); if (a) return lists(values(a[1]));
  if (/^(["']).*\1$/.test(t)) return [t.slice(1, -1)];
  switch (t) { case "number": return NUM; case "int": case "integer": return NUM.filter(Number.isInteger); case "string": return STR; case "boolean": return [false, true]; case "null": return [null]; case "undefined": return [undefined]; }
  throw new Error(t);
}
function* combos(vs) {
  const top = vs.reduce((s, v) => s + v.length - 1, 0);
  function* pick(i, left) {
    if (i === vs.length) { if (left === 0) yield []; return; }
    for (let k = 0; k <= Math.min(left, vs[i].length - 1); k++) for (const r of pick(i + 1, left - k)) yield [vs[i][k], ...r];
  }
  for (let s = 0; s <= top; s++) yield* pick(0, s);
}
const show = v => { try { return typeof v === "number" || v === undefined ? (Object.is(v, -0) ? "-0" : String(v)) : JSON.stringify(v, (k, x) => typeof x === "number" && !Number.isFinite(x) ? String(x) : x === undefined ? "undefined" : x) ?? String(v); } catch { return String(v); } };
const holes = v => (typeof v === "number" && Number.isNaN(v)) ? "NaN" : Array.isArray(v) ? v.map(holes).find(Boolean) : undefined;
(async () => {
  let get;
  const names = specs.map(c => c.name);
  try {
    if (/\.(ts|mts|mjs)$/.test(target) || /^\s*(import|export)\b/m.test(fs.readFileSync(target, "utf8"))) {
      const m = await import(url.pathToFileURL(target)); get = n => m[n] ?? m.default?.[n];
    } else {
      const m = new Module(target, module); m.filename = target; m.paths = Module._nodeModulePaths(path.dirname(target));
      m._compile(fs.readFileSync(target, "utf8").replace(/^#!.*/, "") + `\n;module.exports = { ${names.filter(n => /^\w+$/.test(n)).map(n => `${n}: typeof ${n} === "undefined" ? undefined : ${n}`).join(", ")} };`, target);
      get = n => m.exports[n];
    }
  } catch (e) { fs.writeFileSync(out, JSON.stringify({ "": { load: String(e && e.message || e) } })); return; }
  const result = {};
  for (const c of specs) {
    const r = result[c.name] = {}, f = get(c.name);
    if (typeof f !== "function") { r.skip = "export it, so that it can be called"; continue; }
    let vs; try { vs = c.params.map(p => values(p.type)); } catch (e) { r.skip = `cannot make values for type '${e.message}'`; continue; }
    const ps = c.params.map(p => p.name), olds = ps.map(n => "fc_old_" + n);
    const req = c.requires.map(q => new Function(...ps, `return (${q})`)), ens = c.ensures.map(q => [q[0], new Function("result", ...ps, ...olds, `return (${q[1]})`)]);
    let ran = 0, cap = Infinity; const stop = Date.now() + limit * 1000 / specs.length;
    for (const a0 of combos(vs)) {
      if (ran >= 20000 || Date.now() > stop) break;
      const big = Math.max(0, ...a0.map(size));
      if (big >= cap) continue;
      const args = structuredClone(a0);
      try { if (!req.every(q => q(...args))) continue; } catch { continue; }
      const was = structuredClone(args); ran++;
      const input = ps.map((n, i) => `${n}=${show(was[i])}`).join(", ").slice(0, 300);
      let got;
      try { got = timed(() => f(...args)); if (got && typeof got.then === "function") got = await got; }
      catch (e) {
        if (c.raises.includes(e && e.name)) continue;
        if (big > 100 && (slow(e) || e instanceof RangeError)) { cap = big; continue; }
        if (slow(e)) { Object.assign(r, { input, error: "Timeout: still running after 1 s", line: c.line }); break; }
        const at = String(e && e.stack || "").split("\n").map(l => /:(\d+):\d+\)?$/.exec(l)?.[1] && l.includes(path.basename(target)) ? +/:(\d+):\d+\)?$/.exec(l)[1] : 0).find(Boolean);
        Object.assign(r, { input, error: String(e && e.name ? `${e.name}: ${e.message}` : e).slice(0, 200), line: at || c.line }); break;
      }
      let bad = null;
      for (const [text, q] of ens) { let ok = false; try { ok = q(got, ...args, ...was); } catch { } if (!ok) { bad = text; break; } }
      if (bad) { Object.assign(r, { input, broke: bad, got: show(got).slice(0, 120) }); break; }
      if (holes(got)) { Object.assign(r, { input, hole: "NaN", got: show(got).slice(0, 120) }); break; }
      if (got === undefined && c.returns) { Object.assign(r, { input, hole: "undefined", got: "undefined" }); break; }
    }
    r.ran = ran;
  }
  fs.writeFileSync(out, JSON.stringify(result));
})();
'''

SWIFT_INTS = {"Int": (-2**63, 2**63 - 1), "UInt": (0, 2**64 - 1), "Int8": (-128, 127), "UInt8": (0, 255), "Int16": (-32768, 32767),
              "UInt16": (0, 65535), "Int32": (-2**31, 2**31 - 1), "UInt32": (0, 2**32 - 1), "Int64": (-2**63, 2**63 - 1), "UInt64": (0, 2**64 - 1)}


def rename_old(expr, names):
    return old(expr, [{"name": n} for n in names])


def contracts_of(path):
    """Functions with `//@` or `#@` lines above them, in Python, JavaScript, TypeScript or Swift."""
    lang = "swift" if path.suffix == ".swift" else SCRIPT_EXT[path.suffix]
    lines, out, i = path.read_text(errors="replace").splitlines(), [], 0
    mark = "#@" if lang == "py" else "//@"
    while i < len(lines):
        if not lines[i].strip().startswith(mark):
            i += 1
            continue
        c = {"requires": [], "ensures": [], "raises": []}
        while i < len(lines) and (lines[i].strip().startswith((mark, "//", "#", "*", "/*", "@")) or not lines[i].strip()):
            s = lines[i].strip()
            if s.startswith(mark):
                w = s[len(mark):].strip().split(None, 1)
                if len(w) != 2 or w[0] not in c:
                    die(f"{path}:{i + 1}: cannot read contract '{s}' (use requires, ensures or raises)")
                c[w[0]].append(w[1])
            i += 1
        if i >= len(lines):
            break
        head = " ".join(x.strip() for x in lines[i:i + 12])
        c["line"] = i + 1
        if lang == "py":
            m = re.match(r"(?:async )?def (\w+)\s*\(", head)
            names = []
        elif lang == "js":
            m = re.match(r"(?:export )?(?:default )?(?:async )?function\s+(\w+)\s*\((.*?)\)\s*(?::\s*([^{]+?))?\s*\{", head) or \
                re.match(r"(?:export )?(?:const|let|var) (\w+)\s*=\s*(?:async )?\((.*?)\)\s*(?::\s*(.+?))?\s*=>", head)
            if m:
                doc = {}
                for ln in lines[max(0, i - 25):i]:
                    dm = re.search(r"@param\s*\{([^}]+)\}\s*\[?(\w+)", ln)
                    if dm:
                        doc[dm[2]] = dm[1]
                c["params"] = []
                for p in filter(None, (x.strip() for x in m[2].split(","))):
                    pm = re.match(r"(\w+)\??\s*(?::\s*([^=]+))?", p)
                    c["params"].append({"name": pm[1] if pm else p, "type": ((pm and pm[2]) or doc.get(pm[1] if pm else p) or "unknown").strip()})
                names = [p["name"] for p in c["params"]]
                body = "\n".join(lines[i:i + 200])
                c["returns"] = bool(re.search(r"\breturn\s+[^;\s]", body)) and "void" not in (m[3] or "")
        else:
            m = re.match(r"(?:(?:public|internal|private|fileprivate|static|@\w+)\s+)*func (\w+)\s*\((.*?)\)\s*(throws\s*)?(?:->\s*([^{]+?))?\s*\{", head)
            if m:
                c["params"], c["throws"], c["ret"] = [], bool(m[3]), (m[4] or "Void").strip()
                for p in filter(None, (x.strip() for x in m[2].split(","))):
                    pm = re.match(r"(\w+)(?:\s+(\w+))?\s*:\s*(inout\s+)?(\[?\w+\]?)", p)
                    if not pm:
                        die(f"{path}:{i + 1}: cannot read parameter '{p}'")
                    c["params"].append({"label": pm[1], "name": pm[2] or pm[1], "inout": bool(pm[3]), "type": pm[4]})
                names = [p["name"] for p in c["params"]]
        if not m:
            die(f"{path}:{i + 1}: no function after the contract")
        c["name"] = m[1]
        if lang == "py":
            names = re.findall(r"(\w+)\s*(?=[:,=)])", head[m.end():head.find(")", m.end()) + 1])
        c["ensures"] = [[e, rename_old(e, names)] for e in c["ensures"]]
        out.append(c)
        i += 1
    return out


def swift_harness(c):
    def vals(t):
        lo, hi = SWIFT_INTS[t]
        v = [x for x in (0, 1, -1, 2, 3, 5, 8, 10, 25, 30, 64, 90, 99, 100, 101, 127, 128, 255, 256, 1000, 65536, hi, lo) if lo <= x <= hi]
        return "[" + ", ".join(dict.fromkeys(str(x) for x in v)) + f"] as [{t}]"
    P, sets = c["params"], []
    for p in P:
        t, inner = p["type"], p["type"].strip("[]")
        if t in SWIFT_INTS:
            sets.append(vals(t))
        elif t == "Bool":
            sets.append("[false, true]")
        elif t == "Double":
            sets.append("[0, 1, -1, 0.5, 2, 10, 100, 1e9, .infinity] as [Double]")
        elif t == "String":
            sets.append('["", "a", " ", "ab", "aa", "0", "A b", "-1", "\\u{1F600}"]')
        elif t.startswith("[") and inner in SWIFT_INTS:
            sets.append(f"fcLists({vals(inner)})")
        else:
            return None
    n = len(P)
    lines = ["import Foundation", "nonisolated(unsafe) var fcCase = [CChar](repeating: 0, count: 2048)",
             "func fcLists<T>(_ v: [T]) -> [[T]] { [[]] + v.prefix(8).map { [$0] } + [Array(v.prefix(2)), Array(v.prefix(2).reversed()), Array(v.prefix(5)), Array(v.prefix(5).reversed()), Array(v.prefix(12))] }",
             "func fcNote(_ s: String) { s.withCString { p in _ = strlcpy(&fcCase, p, 2048) } }",
             'func fcDied(_ s: Int32) { write(2, "\\nFCINPUT ", 9); write(2, fcCase, strlen(fcCase)); write(2, "\\n", 1); signal(s, SIG_DFL); raise(s) }',
             'func fcSlow(_ s: Int32) { write(1, "\\nFCHANG\\nFCINPUT ", 16); write(1, fcCase, strlen(fcCase)); write(1, "\\n", 1); _exit(78) }', "signal(SIGALRM, fcSlow)",
             "for s in [SIGTRAP, SIGILL, SIGABRT, SIGSEGV, SIGBUS] { signal(s, fcDied) }", "var fcRan = 0"]
    lines += [f"let fcV{i} = {s}" for i, s in enumerate(sets)]
    tops = " + ".join(f"fcV{i}.count - 1" for i in range(n)) or "0"
    lines.append(f"outer: for fcSum in 0...({tops}) {{")
    for i in range(n):
        lines.append("  " * (i + 1) + f"for fcI{i} in 0..<fcV{i}.count {{")
    pad = "  " * (n + 1)
    if n:
        lines.append(pad + f"if {' + '.join(f'fcI{i}' for i in range(n))} != fcSum {{ continue }}")
    for i, p in enumerate(P):
        lines.append(pad + f"{'var' if p['inout'] else 'let'} {p['name']} = fcV{i}[fcI{i}]; let fc_old_{p['name']} = {p['name']}; _ = fc_old_{p['name']}")
    for q in c["requires"]:
        lines.append(pad + f"if !({q}) {{ continue }}")
    lines.append(pad + 'fcNote("' + ", ".join(f"{p['name']}=\\(fc_old_{p['name']})" for p in P) + '"); fcRan += 1; alarm(2)')
    call = f"{c['name']}(" + ", ".join(("" if p["label"] == "_" else p["label"] + ": ") + ("&" if p["inout"] else "") + p["name"] for p in P) + ")"
    if c["throws"]:
        call = "(try? " + call + ")"
    void = c["ret"] in ("Void", "()")
    lines.append(pad + (call if void else f"let result = {call}; _ = result"))
    for k, (_, q) in enumerate(c["ensures"]):
        got = ("" if void else "result=\\(result) ") + " ".join(f"{p['name']}=\\({p['name']})" for p in P if p["inout"])
        lines.append(pad + f'if !({q}) {{ print("FCENSURES {k} {got}"); print("FCINPUT " + String(cString: fcCase)); exit(77) }}')
    lines.append(pad + "if fcRan >= 200000 { break outer }")
    lines += ["  " * (i + 1) + "}" for i in reversed(range(n))] + ["}", 'print("FCRAN \\(fcRan)")']
    return "\n".join(lines) + "\n"


def test_more(path, only, timeout, want_values):
    """Contracts in Python, JavaScript, TypeScript and Swift."""
    path = path.resolve()
    src = Sources([path])
    cs = [c for c in contracts_of(path) if not only or c["name"] in only]
    if not cs:
        die(f"{path.name}: no function with contracts" + (f" named {', '.join(only)}" if only else ""))
    cards, notes, bad = [], [], False
    base = lambda c, line=None: {"where": f"{src.show(path)}:{line or c['line']}", "function": c["name"],
                                 "again": f"faultcard test {src.show(path)} -f {c['name']}"}

    def settle(c, r):
        nonlocal bad
        if r.get("skip") or r.get("ran") == 0:
            bad = True
            cards.append(Card(kind="not-tried", title=r.get("skip") or "no input meets its `requires`, so nothing was tried", **base(c)))
        elif r.get("broke"):
            cards.append(Card(kind="contract", title=f"breaks its promise: {r['broke']}", what=f"gave {r['got']}", input=f"{c['name']}({r['input']})", **base(c)))
        elif r.get("error"):
            cards.append(Card(kind=r["error"].split(":")[0], title=r["error"], code=source_line(path, r["line"]), input=f"{c['name']}({r['input']})",
                              fix="check what ends the loop for this input" if r["error"].startswith("Timeout") else "handle this input, or rule it out with `requires`; if the error is meant, add `raises NAME`", **base(c, r["line"])))
        elif r.get("hole"):
            cards.append(Card(kind="silent-" + r["hole"].lower(), title=f"returns {r['hole']} without an error", what=f"gave {r['got']}",
                              input=f"{c['name']}({r['input']})", fix="JavaScript stays silent here: check the index, the length or the number before using it", **base(c)))
        else:
            notes.append(f"{c['name']} {r['ran']} inputs")

    if path.suffix == ".swift":
        swiftc = tool("swiftc") or die("swiftc not found")
        for c in cs:
            h = swift_harness(c)
            if h is None:
                settle(c, {"skip": "cannot make values for these parameters (whole numbers, Bool, Double, String and lists of whole numbers only)"})
                continue
            with tempfile.TemporaryDirectory() as d:
                Path(d, "main.swift").write_text(h)
                exe = Path(d, "t")
                b = sh([swiftc, "-g", "-Onone", "-swift-version", "5", str(path), str(Path(d, "main.swift")), "-o", str(exe)])
                if b.returncode:
                    errs, _ = diagnostics(b.stderr, src)
                    bad = True
                    cards += errs[:2] or [Card(kind="build", title=b.stderr.strip()[-300:])]
                    continue
                card, raw, late = execute([str(exe)], src, "", timeout, want_values)
            case = re.search(r"^FCINPUT (.*)$", raw, re.M)
            broke, ran = re.search(r"^FCENSURES (\d+) ?(.*)$", raw, re.M), re.search(r"^FCRAN (\d+)$", raw, re.M)
            if late:
                bad = True
                cards.append(Card(kind="timeout", title=f"did not finish in {timeout:g} s", **base(c)))
            elif "\nFCHANG" in raw:
                if any(abs(float(x)) > 100 for x in re.findall(r"-?\d+", case[1] if case else "")):
                    notes.append(f"{c['name']}: stopped at {case[1]}, which takes long")
                else:
                    settle(c, {"error": "Timeout: still running after 2 s", "line": c["line"], "input": case[1] if case else ""})
            elif broke:
                settle(c, {"broke": c["ensures"][int(broke[1])][0], "got": broke[2].strip(), "input": case[1] if case else "", "ran": 1})
            elif card:
                card = swift_card(card, raw)
                card.update({k: v for k, v in base(c).items() if not card.get(k)})
                card["input"] = f"{c['name']}({case[1]})" if case else None
                cards.append(card)
            else:
                settle(c, {"ran": int(ran[1]) if ran else 0})
        return cards, notes, bad

    lang = SCRIPT_EXT[path.suffix]
    with tempfile.TemporaryDirectory() as d:
        out, h = Path(d, "out.json"), Path(d, "faultcard_test" + (".py" if lang == "py" else ".cjs"))
        h.write_text(PY_TEST if lang == "py" else JS_TEST)
        exe = shlex.split(os.environ.get("PYTHON") or shutil.which("python3") or sys.executable) if lang == "py" else \
            [shutil.which("node") or die("node not found"), "--no-warnings"]
        try:
            r = sh([*exe, str(h), str(out), str(timeout * 0.8), str(path), json.dumps(cs)], timeout=timeout + 5, stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired:
            return [Card(kind="timeout", where=src.show(path), title=f"did not finish in {timeout:g} s", fix="one input may make a loop endless; try one function with -f")], [], True
        got = json.loads(out.read_text()) if out.is_file() else {"": {"load": (r.stderr.strip().splitlines() or ["the test ended early"])[-1]}}
    if "" in got:
        return [Card(kind="build", where=src.show(path), title="the file does not load: " + got[""]["load"][:200])], [], True
    for c in cs:
        settle(c, got[c["name"]])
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
    if argv[:1] == ["brief"]:
        bp = argparse.ArgumentParser(prog="faultcard brief", description="Run a command, or read a log from standard input, and print it short.")
        bp.add_argument("-n", "--lines", type=int, default=40, help="about how many lines to print")
        bp.add_argument("--timeout", type=float, default=0)
        b = bp.parse_args(argv[1:])
        return cmd_brief(tail, max(8, b.lines), b.timeout)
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
    s = sub.add_parser("map", help="names and line numbers of what is in the code")
    s.add_argument("files", nargs="+")
    s.add_argument("-k", "--name", default="", help="only names that match this pattern")
    s.add_argument("--limit", type=int, default=60, help="at most this many files")
    s = sub.add_parser("show", help="print only the named functions or lines")
    s.add_argument("file")
    s.add_argument("names", nargs="+")
    s.add_argument("--plain", action="store_true", help="without line numbers")
    sub.add_parser("brief", help="run a command and print its output short")
    a = ap.parse_args(argv)

    if a.cmd == "map":
        return cmd_map(a.files, a.name, a.limit)
    if a.cmd == "show":
        return cmd_show(a.file, a.names, not a.plain)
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
    kinds = {"script" if f.suffix in SCRIPT_EXT else "swift" if f.suffix == ".swift" else "c" for f in files}
    if a.cmd == "run" and len(kinds) > 1:
        die("give files of one language at a time")
    if a.cmd == "run" and kinds == {"script"}:
        if len(files) > 1:
            die("give the one file that starts the program; its imports are followed")
        cards, late = run_script(files[0], tail, a.stdin, a.timeout)
        emit(cards, clean_note(), a.json)
        return 2 if late or any(c["kind"] == "build" for c in cards) else 1 if cards else 0
    extra = [f"-{k}{v}" for k in "IDLl" for v in getattr(a, "opt_" + k)] + shlex.split(a.cflags)

    if a.cmd == "test":
        cards, notes, bad = [], [], False
        store = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "faultcard"
        for f in files:
            key = store / cache_key([f.resolve()], extra, a.function, a.timeout)
            if key.is_file() and not a.fresh:
                notes.append(key.read_text() + " (same as last time)")
                continue
            c, n, b = test_more(f, a.function, a.timeout, not a.no_values) if f.suffix in SCRIPT_EXT or f.suffix == ".swift" else \
                test_file(f, extra, a.function, a.timeout, not a.no_values)
            cards, bad = cards + c, bad or b
            notes += n
            if not c:
                store.mkdir(parents=True, exist_ok=True)
                key.write_text(", ".join(n))
        emit(cards, "; ".join(notes) + " (tried, not proved)", a.json)
        return 2 if bad and not any(c["kind"] not in ("build", "timeout", "stopped", "not-tried") for c in cards) else 1 if cards else 0

    if kinds == {"swift"}:
        cards, code = run_swift(files, extra, tail, a.stdin, a.timeout, not a.no_values)
        emit(cards, clean_note(), a.json)
        return code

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
