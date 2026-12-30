---
name: faultcard
description: Check C, C++ or Objective-C code after writing or changing it, or find why a C/C++ program crashes, gives wrong numbers or reads bad memory. Prints one short card per fault with the line, the values at that moment, and the likely repair.
---

# faultcard

Needs clang and Python 3.9 or newer. One file, no packages. Tested on macOS only.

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
