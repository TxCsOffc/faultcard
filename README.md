# faultcard

Runs C, C++ and Objective-C with the checks clang already has, and prints one short card per fault: the line, the values at that moment, and the likely repair. Made for coding agents, which otherwise read pages of sanitizer output.

One Python file, no packages. Needs clang and Python 3.9 or newer. **Tested on macOS on Apple silicon only.**

```c
int sum_wrong(int *a, int n) {
    int s = 0;
    for (int i = 0; i <= n; i++) {
        s += a[i];
    }
    return s;
}
```

Compiled with `-Wall -Wextra`, this gives no warning and prints a wrong number. With faultcard:

```text
$ python3 faultcard.py run examples/past_the_end.c
examples/past_the_end.c:6 in sum_wrong: read past the end of 'pcs'
  code   s += a[i];
  what   reads 4 bytes; 'pcs' has 20 bytes (line 12)
  values n=5, s=62, i=5
  fix    `i <= n` lets i reach 5, one too far: use `i < n`
```

## Rules it tries to break

Write what must be true above a function. `faultcard test` calls it with many inputs, small ones first, and shows the first that breaks a rule or reads bad memory.

```c
//@ requires *player >= 0 && *player <= 100
//@ ensures *player >= 0 && *player <= 100
void heal(int *player) {
    *player = *player + 25;
}
```

```text
$ python3 faultcard.py test examples/health.c -f heal
examples/health.c:3 in heal: breaks its promise: *player >= 0 && *player <= 100
  what   gave player={115}
  input  heal(player={90})
  again  faultcard test examples/health.c -f heal
```

`result` is the returned value and `old(x)` a value from before the call. It works for whole numbers and pointers to them. An unchanged file that passed is not run again. The idea of contracts comes from [Rattle](https://github.com/anthropics/rattle), which proves them. faultcard only tries inputs. Short replies, small failing inputs and reused results are ideas from [Blood](https://github.com/anomalyco/blood).

## Shaders on macOS

`run` and `exec` also turn on Metal's shader checks, so a shader that leaves its buffer gets a card too:

```text
$ python3 faultcard.py run examples/gpu.m --cflags "-fobjc-arc -framework Foundation -framework Metal" -- sum_wrong
shader source:6 in sum_wrong: shader reads past the end of 'pcs'
  what   at byte 20; the buffer has 20 bytes, so 0..19 is valid
  fix    keep the index below the number of elements, or make the buffer larger
```

Metal does not report wrong arithmetic. For that, put `//@` rules on functions in a `.metal` file and use `test`. They are compiled for the CPU, where an overflow is seen:

```text
$ python3 faultcard.py test examples/light.metal
examples/light.metal:7 in tile_of: number does not fit its type
  code   return (x * 65537 >> 4) & 15;
  what   65535 * 65537 does not fit in int
  values x=65535
  input  tile_of(x=65535)
```

This works for functions of whole numbers and lists of them, not for textures, vectors or `float`.

## Commands

| Command | What it does |
|---|---|
| `run FILES [-- ARGS]` | build with checks, run, print a card |
| `run --deep` | also look for leaks and memory that was never set. Starts the program several more times |
| `run --strict` | also stop when storing a number changes it |
| `run --guess` | also print what clang suspects but did not see happen. Often wrong |
| `test FILE [-f NAME]` | try functions with `//@` rules |
| `flags`, `exec -- ./program` | use your own build system |
| `read < report.txt` | turn an existing sanitizer report into a card |

`--json` prints one object. Exit code: 0 nothing found, 1 a fault, 2 it could not be checked.

For agents: copy [`skills/faultcard`](skills/faultcard/SKILL.md) into your tool's folder of skills and give it the path to `faultcard.py`.

## Measured on known bugs

[Juliet 1.3](https://github.com/arichardson/juliet-test-suite-c) from NIST has small programs in a faulty and a repaired version. These are 224 cases from 16 classes that were not looked at while writing the tool:

| | |
|---|---|
| fault found in the faulty version | 204 of 224 |
| card points at the marked lines | 185 of 224 |
| false alarm on the repaired version | 2 of 224 |
| text to read per fault | 347 characters, against 1,905 from clang and its sanitizers |

An earlier version also printed clang's guesses by default. On another 224 cases it gave 54 false alarms, so guesses are now off unless you ask.

Leak and never-set classes ran with `--deep`, integer classes with `--strict`. Cases that need Windows, the network, random numbers or typed input were left out, and so were two classes: one has no fault on 64-bit, and the repaired code of the other has a fault of its own. To repeat it:

```sh
git clone --depth 1 https://github.com/arichardson/juliet-test-suite-c
python3 bench/juliet.py juliet-test-suite-c --set test --skip 14 -n 14
```

## What it does not do

- "ok" means this run with this input had no fault. It is not a proof.
- The faults are found by clang's AddressSanitizer and UndefinedBehaviorSanitizer. faultcard chooses the flags, adds values from the debugger, watches wide-string functions and explains.
- Memory misused inside a library that was built without the checks can be missed.
- Unsigned numbers may wrap around in C, so that is not reported.
- It does not see races between threads. On the GPU it sees wrong memory use through Metal on macOS, but not missing barriers, NaN or wrong colors. A program that does its own GPU addressing may not start under Metal's checks.
- The suggested repair is a hint. Read the code before you follow it.

## Tests

```sh
python3 -m unittest tests.test_faultcard
```

[MIT](LICENSE). Written with Claude Code.
