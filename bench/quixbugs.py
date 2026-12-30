#!/usr/bin/env python3
"""Measure faultcard on QuixBugs: 40 small Python programs, each with one known bug and a repaired version.

    git clone --depth 1 https://github.com/jkoppel/QuixBugs
    python3 bench/quixbugs.py QuixBugs

run:  the program is called with QuixBugs' own test inputs; does the card point at the faulty line?
test: no inputs are given, only types and the rule "same result as the repaired version, where that one works";
      is an input found?
The repaired versions go through the same steps, and every card there is a false alarm.
"""
import argparse
import concurrent.futures as cf
import difflib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOL = HERE.parent / "faultcard.py"


def fc(*args, cwd):
    r = subprocess.run([sys.executable, str(TOOL), *map(str, args)], capture_output=True, text=True, cwd=cwd, timeout=60)
    try:
        return r.returncode, json.loads(r.stdout)["faults"], r.stderr
    except (ValueError, KeyError):
        return r.returncode, [], r.stdout + r.stderr


CHECK = """
import json, signal, sys
sys.path.insert(0, sys.argv[1])
f = getattr(__import__(sys.argv[2]), sys.argv[2])
def ring(*a): raise TimeoutError
signal.signal(signal.SIGALRM, ring)
keep = []
for args, want in json.load(sys.stdin):
    signal.setitimer(signal.ITIMER_REAL, 0.5)
    try:
        got = f(*json.loads(json.dumps(args)))
        list(got) if hasattr(got, "__next__") else None
        keep.append([args, want])
    except TimeoutError: pass
    finally: signal.setitimer(signal.ITIMER_REAL, 0)
print(json.dumps(keep))
"""


def kind_of(values):
    """A type that covers these JSON values, or None."""
    if all(type(v) is int for v in values):
        return "int"
    if all(type(v) in (int, float) for v in values):
        return "float"
    if all(type(v) is str for v in values):
        return "str"
    if all(type(v) is list for v in values):
        inner = kind_of([x for v in values for x in v] or [0])
        return inner and f"list[{inner}]"
    return None


def faulty_lines(bad, good):
    out = set()
    a, b = bad.splitlines(), good.splitlines()
    a = [x.rstrip() for x in a[:next((i for i, x in enumerate(a) if x.startswith('"""')), len(a))]]
    b = [x.rstrip() for x in b[:next((i for i, x in enumerate(b) if x.startswith('"""')), len(b))]]
    for op, i, j, _, _ in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op == "replace" or op == "delete":
            out |= {k + 1 for k in range(i, j) if a[k].strip()}
        elif op == "insert":
            out |= {i, i + 1}  # something is missing between these two
    return out


def one(root, name):
    bad, good = ((root / d / f"{name}.py").read_text() for d in ("python_programs", "correct_python_programs"))
    cases = [json.loads(x) for x in (root / "json_testcases" / f"{name}.json").read_text().splitlines() if x.strip()]
    cases = [(c[0] if isinstance(c[0], list) else [c[0]], c[1]) for c in cases]
    keep = subprocess.run([sys.executable, "-c", CHECK, str(root / "correct_python_programs"), name], input=json.dumps(cases), text=True, capture_output=True, timeout=30)
    cases = json.loads(keep.stdout)  # without the few that take seconds even when repaired
    res = {"name": name}
    for which, text in (("bad", bad), ("good", good)):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d).resolve()
            (d / f"{name}.py").write_text(text)
            (d / "main.py").write_text(
                f"import json\nfrom {name} import {name}\nfor args, want in json.loads({json.dumps(json.dumps(cases))}):\n"
                f"    got = {name}(*args)\n    got = list(got) if hasattr(got, '__next__') else got\n"
                f"    got = json.loads(json.dumps(got))\n"
                f"    assert got == want or isinstance(want, float) and abs(got - want) < 0.01, f'{name}({{args}}) gave {{got}}, not {{want}}'\n")
            _, cards, raw = fc("run", "main.py", "--json", "--timeout", 4, cwd=d)
            res[which + "_run"] = cards[:1]
            if cards and which == "bad":
                c = cards[0]
                res["card"] = sum(len(str(c.get(k, ""))) + 8 for k in ("where", "function", "title", "code", "from", "what", "values", "fix"))
                try:
                    r = subprocess.run([sys.executable, "main.py"], capture_output=True, text=True, cwd=d, timeout=4)
                    res["plain"] = len(r.stderr)
                except subprocess.TimeoutExpired:
                    res["plain"] = 0
            m = re.search(rf"^def {name}\((.*?)\):", text, re.M)
            names = [x.strip().split("=")[0] for x in m[1].split(",")] if m else []
            types = [kind_of([a[i] for a, _ in cases if i < len(a)]) for i in range(len(names))]
            if m and names and all(types) and len(cases[0][0]) == len(names):
                (d / "repaired.py").write_text(good)
                pre = re.search(r"Precondition:?\n(.*?)(?:\n\n|\Z)", bad, re.S)
                need = [x.strip() for x in pre[1].splitlines()] if pre else []
                rules = []
                for x in need:
                    try:
                        compile(x, "rule", "eval")
                        rules.append(f"#@ requires {x}\n")
                    except SyntaxError:
                        pass
                sig = ", ".join(f"{n}: {t}" for n, t in zip(names, types))
                rules.append("#@ requires works([" + ", ".join(names) + "])\n")
                wrapped = text.replace(m[0], "".join(rules) + "#@ ensures same(result, [" + ", ".join(f"old({n})" for n in names) + f"])\ndef {name}({sig}):", 1)
                (d / f"{name}.py").write_text(
                    f"import copy\nfrom repaired import {name} as repaired_version\n"
                    "def plain(x): return list(x) if hasattr(x, '__next__') else x\n"
                    "def works(args):\n    plain(repaired_version(*copy.deepcopy(args)))\n    return True\n"
                    "def same(got, args):\n    want = plain(repaired_version(*args)); got = plain(got)\n"
                    "    return got == want or isinstance(want, float) and abs(got - want) < 0.01\n" + wrapped)
                code, cards, raw = fc("test", f"{name}.py", "--fresh", "--json", "--timeout", 6, cwd=d)
                res[which + "_test"] = cards[:1]
    res["lines"] = sorted(faulty_lines(bad, good))
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("root", type=Path)
    ap.add_argument("-j", type=int, default=8)
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args()
    names = sorted(p.stem for p in (a.root / "json_testcases").glob("*.json") if (a.root / "python_programs" / p.name.replace(".json", ".py")).is_file())
    with cf.ThreadPoolExecutor(a.j) as ex:
        rs = list(ex.map(lambda n: one(a.root, n), names))
    crashed = [r for r in rs if r["bad_run"] and r["bad_run"][0].get("where", "").startswith(r["name"] + ".py")]
    line = lambda r: int(r["bad_run"][0].get("where", ":0").rsplit(":", 1)[-1])
    near = [r for r in crashed if line(r) in r["lines"]]
    print(f"programs {len(rs)}")
    print(f"run:  fault seen in {sum(bool(r['bad_run']) for r in rs)}; {len(crashed)} crash or hang, card on the faulty line in {len(near)}")
    print(f"      false alarm on the repaired version: {sum(bool(r['good_run']) for r in rs)}")
    t = [r for r in rs if "bad_test" in r]
    real = lambda c: c and c[0]["kind"] not in ("not-tried", "build", "timeout")
    print(f"test: {len(t)} have inputs it can make; failing input found without any test in {sum(bool(real(r['bad_test'])) for r in t)}")
    print(f"      false alarm on the repaired version: {sum(bool(real(r.get('good_test'))) for r in t)}")
    sized = [r for r in crashed if r.get("plain")]
    if sized:
        print(f"text per crash: card {sum(r['card'] for r in sized) // len(sized)} characters, traceback {sum(r['plain'] for r in sized) // len(sized)}")
    if a.v:
        for r in rs:
            show = lambda k: [(c["kind"], (c.get("where") or "").split(":")[-1], c["title"][:50], (c.get("input") or "")[:50]) for c in r.get(k) or []]
            print(r["name"], r["lines"], "RUN", show("bad_run"), "TEST", show("bad_test"), "GOOD", show("good_run"), show("good_test"))


if __name__ == "__main__":
    main()
