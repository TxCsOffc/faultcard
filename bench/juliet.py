#!/usr/bin/env python3
"""Measure faultcard on NIST's Juliet 1.3 suite, where every bug and its repaired twin are known.

    python3 bench/juliet.py PATH_TO_JULIET [--set dev|test] [-n PER_CLASS] [-j JOBS]

Each case is built twice: with only the faulty code, and with only the repaired code.
  found     a card of the right kind for the faulty code
  line      the card points into the lines Juliet marks as the flaw
  alarm     any card for the repaired code (it should be silent)
The `dev` cases were used while writing the tool, and so were the first 14 `test` cases of each class: they showed that
clang's guesses are wrong too often. `--set test --skip 14` were not looked at before the published measurement.
"""
import argparse, collections, concurrent.futures as cf, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path

IO = Path(tempfile.gettempdir(), "faultcard-juliet-io.o")  # Juliet's own printing helpers
TOOL = Path(__file__).resolve().parent.parent / "faultcard.py"
END = {"stack-buffer-overflow", "heap-buffer-overflow", "global-buffer-overflow", "dynamic-stack-buffer-overflow",
       "stack-buffer-underflow", "index-out-of-bounds", "wild", "param-overlap", "negative-size-param", "null",
       "analyzer", "library-check", "array-bounds", "fortify-source", "bad-free"}
RIGHT = {
    121: END, 122: END, 124: END, 126: END, 127: END,
    190: {"integer-overflow", "conversion"}, 191: {"integer-overflow", "conversion"}, 369: {"division-by-zero"},
    401: {"leak"}, 415: {"double-free", "heap-use-after-free"}, 416: {"heap-use-after-free", "stack-use-after-scope", "stack-use-after-return",
                                                                     "return-stack-address"},
    457: {"uninitialized", "sometimes-uninitialized", "conditional-uninitialized", "null", "wild"},
    476: {"null"}, 590: {"bad-free"}, 758: {"uninitialized", "sometimes-uninitialized", "conditional-uninitialized", "null", "wild",
                                          "missing-return", "return-type", "bad-shift", "undefined"},
    761: {"bad-free"},
}
# Left out: CWE680 needs a 32-bit size_t, so on a 64-bit Mac the "faulty" code has no fault. In CWE843 the repaired
# code has a fault of its own: it reads a variable after its block has ended.
SKIP = re.compile(r"w32|socket|fgets|fscanf|rand|environment|_file_|console|wchar_t_file|listen|connect|_12\.")


def pick(root, which, per, skip=0):
    out = []
    for d in sorted((root / "testcases").iterdir()):
        cwe = int(re.match(r"CWE(\d+)", d.name)[1])
        if cwe not in RIGHT:
            continue
        files = [f for f in d.rglob("*") if re.search(r"_\d\d\.(c|cpp)$", f.name) and not SKIP.search(f.name)]
        files = [f for f in files if f.name.endswith(("_01.c", "_01.cpp")) == (which == "dev")]
        files.sort(key=lambda f: hashlib.sha256(f.name.encode()).hexdigest())
        out += [(cwe, f) for f in files[skip:skip + per]]
    return out


def flaw_lines(path):
    text, ok = path.read_text(errors="replace").splitlines(), set()
    for i, ln in enumerate(text):
        if "FLAW" in ln:
            j = i
            while j < len(text) and "*/" not in text[j]:
                j += 1
            ok |= set(range(j + 1, j + 8))
    return ok


def raw_size(cwe, f, sup, flags):
    """What an agent reads today: compiler warnings plus the sanitizer's own report."""
    with tempfile.TemporaryDirectory() as d:
        cc = "clang++" if f.suffix == ".cpp" else "clang"
        base = subprocess.run([sys.executable, TOOL, "flags"], capture_output=True, text=True).stdout.split()
        b = subprocess.run([cc, *base, "-Wall", "-Wextra", f, IO, *flags, "-o", d + "/x", "-Wno-deprecated"],
                           capture_output=True, text=True, errors="replace")
        r = subprocess.run([d + "/x"], capture_output=True, text=True, errors="replace", timeout=30,
                           env={**os.environ, "ASAN_OPTIONS": "abort_on_error=0"}) if b.returncode == 0 else None
        return len(b.stderr) + (len(r.stderr) if r else 0)


def one(job):
    cwe, f, sup = job
    res = {"cwe": cwe, "file": f.name}
    for side, omit in (("bad", "OMITGOOD"), ("good", "OMITBAD")):
        flags = ["-I", str(sup), "-D", "INCLUDEMAIN", "-D", omit]
        cmd = [sys.executable, str(TOOL), "run", "--json", "--timeout", "15", str(f), *flags, "--cflags", str(IO)]
        if cwe in (401, 457, 758):
            cmd.append("--deep")
        if cwe in (190, 191):
            cmd.append("--strict")
        r = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
        try:
            faults = json.loads(r.stdout)["faults"]
        except (ValueError, KeyError):
            faults = [{"kind": "TOOL-ERROR", "title": (r.stdout + r.stderr)[-300:]}]
        kinds = {x["kind"].split(":")[0] for x in faults}
        if side == "bad":
            hit = [x for x in faults if x["kind"].split(":")[0] in RIGHT[cwe]]
            res["found"] = bool(hit)
            said = {int(n) for x in hit for n in re.findall(r"(?:\w\.\w+:|on line )(\d+)", (x.get("where") or "") + " " + (x.get("fix") or ""))}
            res["line"] = bool(said & flaw_lines(f))
            res["bad_cards"] = faults
            if faults and "TOOL-ERROR" not in kinds:
                txt = subprocess.run([x for x in cmd if x != "--json"], capture_output=True, text=True, errors="replace").stdout
                res["card_chars"] = len(txt)
                res["raw_chars"] = raw_size(cwe, f, sup, ["-I" + str(sup), "-DINCLUDEMAIN", "-D" + omit])
        else:
            if cwe != 401:  # Juliet leaves small leaks in repaired code of other classes, so those reports are right
                faults = [x for x in faults if x["kind"] != "leak"]
            res["alarm"] = bool(faults)
            res["good_cards"] = faults
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("juliet", type=Path)
    ap.add_argument("--set", default="dev", choices=["dev", "test"])
    ap.add_argument("-n", type=int, default=8)
    ap.add_argument("--skip", type=int, default=0, help="leave out the first cases of each class")
    ap.add_argument("-j", type=int, default=8)
    ap.add_argument("-o", type=Path)
    a = ap.parse_args()
    root = a.juliet.resolve()
    subprocess.run(["clang", "-c", "-g", "-w", root / "testcasesupport/io.c", "-o", IO], check=True)
    jobs = [(c, f, root / "testcasesupport") for c, f in pick(root, a.set, a.n, a.skip)]
    with cf.ThreadPoolExecutor(a.j) as ex:
        rs = list(ex.map(one, jobs))
    by = collections.defaultdict(list)
    for r in rs:
        by[r["cwe"]].append(r)
    print(f"{'CWE':>5}{'cases':>7}{'found':>7}{'line':>6}{'alarm':>7}")
    for c, v in sorted(by.items()):
        print(f"{c:>5}{len(v):>7}{sum(r['found'] for r in v):>7}{sum(r['line'] for r in v):>6}{sum(r['alarm'] for r in v):>7}")
    n = len(rs)
    print(f"{'all':>5}{n:>7}{sum(r['found'] for r in rs):>7}{sum(r['line'] for r in rs):>6}{sum(r['alarm'] for r in rs):>7}")
    both = [r for r in rs if r.get("raw_chars") and r["found"]]
    if both:
        c, w = sum(r["card_chars"] for r in both) / len(both), sum(r["raw_chars"] for r in both) / len(both)
        print(f"output per fault: card {c:.0f} characters, compiler and sanitizer {w:.0f} ({w / c:.1f} times more)")
    if a.o:
        a.o.write_text(json.dumps(rs, indent=1))


if __name__ == "__main__":
    main()
