---
name: faultcard
description: "Commands, use them directly without loading this skill: `python3 faultcard.py run FILES [-- ARGS]` builds C, C++, Objective-C or Swift with checks (also runs .py, .js, .ts) and prints the faulty line, values and cause: for crashes, damaged memory, and once after changing C or C++. `python3 faultcard.py map FILE` lists the functions of a big file with line numbers, `python3 faultcard.py show FILE NAME...` prints only those. `python3 faultcard.py brief -- COMMAND` shortens long output when you do not know what to look for; for a question about a log use grep instead. Skip it when the error message already names the line or grep finds the place. Load the skill only to write `//@` rules that find wrong results, for your own build system, or for shaders."
---

# faultcard

Needs Python 3.9 or newer and clang, swiftc or node for their languages. One file, no packages. Tested on macOS only.

## Before reading

- `python3 faultcard.py map FILE` lists what is in it with line numbers. `map DIR -k NAME` finds a definition by name.
- `python3 faultcard.py show FILE NAME [NAME...]` prints only those functions, or lines such as `120-160`.
- `python3 faultcard.py brief -- COMMAND` for builds, tests and other long output. The exit code is the command's. It names a file with the full log: search there with grep if something is missing. `brief < app.log` for an existing log.

If you already know the text you look for, plain grep is shorter still.

## Python, JavaScript, TypeScript, Swift

`python3 faultcard.py run app.py [-- ARGS]`, the same for `.js`, `.mjs`, `.ts`, `.swift`. Python uses `python3` from the PATH, or the one in `PYTHON`. Rules work as below, with `#@` in Python. The types come from hints, `@param {number[]} xs` or TypeScript. `test` calls the function thousands of times: only for functions without side effects.

## After writing or changing C or C++

1. `python3 faultcard.py run FILES [-I DIR] [--cflags "..."] [--stdin TEXT] [-- ARGS]`
2. Repair what the card says, at the cause, not where it shows. Then run the same command again.
3. When it is quiet, run it once with `--deep`: leaks and memory that was never set. This starts the program several more times, so not for programs that send, delete or pay.

Exit code: 0 nothing found, 1 a fault, 2 it could not be checked. 2 is not a pass.

## Functions with clear rules

Write the rules above the function and let it look for an input that breaks them:

```c
//@ requires *health >= 0 && *health <= 100
//@ ensures *health >= 0 && *health <= 100
void heal(int *health) {
```

`python3 faultcard.py test FILE [-f NAME]`

- `result` is the returned value, `old(x)` is a value from before the call.
- Whole numbers and pointers to them only. A pointer followed by `n`, `len`, `count` or `size` is a list of that length. Otherwise it points to one value. Say it yourself with `//@ size list=n`.
- Write the rule from what the function should do, not from what the code does.

## Own build system

`CFLAGS="$(python3 faultcard.py flags)"`, build, then `python3 faultcard.py exec -- ./program ARGS`. For a report from CI: `python3 faultcard.py read < report.txt`.

## Shaders (macOS)

`run` and `exec` turn on Metal's shader checks by themselves. For arithmetic, put rules on the whole-number functions of a `.metal` file and use `test`: they run on the CPU.

## What it cannot say

"ok" means this run, with this input, had no fault. It is not a proof. It does not see missing GPU barriers, NaN in shaders, wrong results that break no rule, or races between threads.
