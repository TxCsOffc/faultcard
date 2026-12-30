import json, os, subprocess, sys, tempfile, unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EX = ROOT / "examples"


def fc(*args, stdin=None):
    r = subprocess.run([sys.executable, str(ROOT / "faultcard.py"), args[0], "--json", *map(str, args[1:])],
                       capture_output=True, text=True, input=stdin, cwd=ROOT,
                       env={**os.environ, "XDG_CACHE_HOME": tempfile.gettempdir() + "/faultcard-tests"})
    return r.returncode, json.loads(r.stdout) if r.stdout.startswith("{") else r.stdout + r.stderr


def snippet(code, *args, ext=".c"):
    with tempfile.TemporaryDirectory() as d:
        f = Path(d, "t" + ext)
        f.write_text(code)
        return fc("run", f, *args)


# name: (arguments, kind of fault, text that has to be somewhere on the card)
RUNS = {
    "loop one too far": (("run", EX / "past_the_end.c"), "stack-buffer-overflow", "use `i < n`"),
    "null": (("run", EX / "small.c", "--", "1"), "null", "'head' is NULL here"),
    "division": (("run", EX / "small.c", "--", "2"), "division-by-zero", "check that zero is not 0"),
    "strlen": (("run", EX / "small.c", "--", "3"), "heap-buffer-overflow", "strlen(...) + 1"),
    "double free": (("run", EX / "small.c", "--", "4"), "double-free", "already freed at"),
    "overflow": (("run", EX / "small.c", "--", "5"), "integer-overflow", "2147483647 + 2 does not fit in int"),
    "negative index": (("run", EX / "small.c", "--", "6"), "index-out-of-bounds", "index is -1"),
    "use after free": (("run", EX / "uaf.cpp"), "heap-use-after-free", "freed at"),
    "vector": (("run", EX / "vec.cpp"), "library-check", "i=5"),
    "exception": (("run", EX / "other.cpp", "--", "a"), "exception", "map::at"),
    "virtual call on null": (("run", EX / "other.cpp", "--", "a", "b"), "null", "p=nullptr"),
    "assert": (("run", EX / "other.cpp", "--", "a", "b", "c"), "assert", "argc=4"),
}


class Faults(unittest.TestCase):
    def test_known_faults(self):
        with ThreadPoolExecutor(6) as ex:
            got = dict(zip(RUNS, ex.map(lambda v: fc(*v[0]), RUNS.values())))
        for name, (code, out) in got.items():
            with self.subTest(name):
                _, kind, text = RUNS[name]
                self.assertEqual(code, 1, out)
                self.assertEqual(out["faults"][0]["kind"], kind)
                self.assertIn(text, " ".join(map(str, out["faults"][0].values())))

    def test_clean_programs_are_silent(self):
        for args in (("run", EX / "small.c"), ("run", EX / "other.cpp")):
            code, out = fc(*args)
            self.assertEqual((code, out["ok"]), (0, True), out)

    def test_exit_code_is_mentioned(self):
        code, out = snippet("int main(void) { return 3; }\n")
        self.assertEqual(code, 0)
        self.assertIn("exit code 3", out["note"])

    def test_build_error(self):
        code, out = snippet("int main(void) { int x = 5 return x; }\n")
        self.assertEqual(code, 2)
        self.assertIn("expected ';'", out["faults"][0]["title"])

    def test_wide_strings(self):
        code, out = snippet('#include <wchar.h>\nint main(void) {\n  wchar_t a[4];\n  wcscpy(a, L"four");\n  return a[0] == 0;\n}\n')
        self.assertEqual(code, 1)
        self.assertTrue(out["faults"][0]["where"].endswith(":4"), out)
        self.assertIn("wcscpy() writes", out["faults"][0]["what"])

    def test_moved_pointer(self):
        code, out = snippet("#include <stdlib.h>\nint main(void) {\n  char *p = malloc(8);\n  p++;\n  free(p);\n}\n")
        self.assertIn("`p++` on line 4", out["faults"][0]["fix"])

    def test_deep_finds_leak_and_unset_memory(self):
        leak = "#include <stdlib.h>\n#include <string.h>\nint main(void) {\n  char *p = malloc(64);\n  memset(p, 1, 64);\n  p = 0;\n  return p != 0;\n}\n"
        unset = '#include <stdio.h>\nstatic void show(int *a) { printf("%d\\n", a[1]); }\nint main(void) {\n  int a[2];\n  a[0] = 1;\n  show(a);\n}\n'
        kinds = [{f["kind"] for f in snippet(c, "--deep")[1]["faults"]} for c in (leak, unset)]
        self.assertIn("leak", kinds[0])
        self.assertIn("uninitialized", kinds[1])

    def test_guesses_only_when_asked(self):
        c = "int main(int n, char **v) {\n  (void)v;\n  int x;\n  if (n > 0) x = 1;\n  return x - 1;\n}\n"
        self.assertEqual(snippet(c)[0], 0)
        self.assertIn("maybe", snippet(c, "--guess")[1]["faults"][0]["title"])

    def test_strict(self):
        c = "int main(int n, char **v) {\n  (void)v;\n  short s = 32767;\n  s = s + n;\n  return s == 0;\n}\n"
        self.assertEqual(snippet(c)[0], 0)
        self.assertEqual(snippet(c, "--strict")[1]["faults"][0]["what"], "32768 became -32768 in short")


class Contracts(unittest.TestCase):
    def test_example(self):
        code, out = fc("test", EX / "health.c", "--fresh")
        self.assertEqual(code, 1)
        by = {f["function"]: f for f in out["faults"]}
        self.assertEqual(set(by), {"heal", "count_weak"})
        self.assertEqual(by["heal"]["input"], "heal(player={90})")
        self.assertIn("115", by["heal"]["what"])
        self.assertIn("use `i < n`", by["count_weak"]["fix"])

    def test_nothing_tried_is_not_ok(self):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d, "t.c")
            f.write_text("//@ requires n > 5 && n < 5\n//@ ensures result == n\nint same(int n) {\n  return n;\n}\n")
            code, out = fc("test", f)
        self.assertEqual(code, 2)
        self.assertIn("nothing was tried", out["faults"][0]["title"])

    def test_second_time_is_reused_and_an_edit_is_not(self):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d, "t.c")
            f.write_text("//@ ensures result >= 0\nint zero(int n) {\n  return n * 0;\n}\n")
            self.assertNotIn("same as last time", fc("test", f)[1]["note"])
            self.assertIn("same as last time", fc("test", f)[1]["note"])
            f.write_text(f.read_text().replace("n * 0", "n % 2"))
            self.assertEqual(fc("test", f)[0], 1)


METAL_REPORT = """=================================================================
Invalid Metal usage: Invalid load in 'device' or 'constant' address space at offset 20, executing compute function: "sum_wrong"
MTLBuffer: pcs, length:20,  gpuAddress: 0x110000088300, resident:Read Write

GPU stack trace:
	* frame #0: sum_wrong() - /program_source:6:14

"""


class Shaders(unittest.TestCase):
    def test_report(self):
        fault = fc("read", stdin=METAL_REPORT)[1]["faults"][0]
        self.assertEqual((fault["kind"], fault["where"]), ("gpu-buffer-overflow", "shader source:6"))
        self.assertIn("'pcs'", fault["title"])

    @unittest.skipUnless(sys.platform == "darwin", "needs Metal")
    def test_on_the_gpu(self):
        flags = ("--cflags", "-fobjc-arc -framework Foundation -framework Metal")
        code, out = fc("run", EX / "gpu.m", *flags, "--", "forever_far")
        if out.get("note") or code == 2:
            self.skipTest("no GPU here")
        self.assertIn("writes past the end of 'out'", out["faults"][0]["title"])

    def test_shader_arithmetic_on_the_cpu(self):
        code, out = fc("test", EX / "light.metal", "--fresh")
        self.assertEqual([(f["kind"], f["input"]) for f in out["faults"]], [("integer-overflow", "tile_of(x=65535)")])


class Reading(unittest.TestCase):
    def test_report_from_elsewhere(self):
        report = "/src/a.c:7:9: runtime error: division by zero\n"
        code, out = fc("read", stdin=report)
        self.assertEqual((code, out["faults"][0]["kind"]), (1, "division-by-zero"))


if __name__ == "__main__":
    unittest.main()
