RTE/UB audit:
- Added `n + 1 < INT_MAX` to the input contract so the `malloc_char_array(n + 1)` call satisfies its strict precondition and `n + 1` cannot overflow.
- Used the standard nonzero-string precondition for `strlen`, which rules out interior NUL bytes and out-of-bounds scanning.
- The implementation writes at most one output byte per input byte, so `Zlength(out_chars) <= n` matches the allocated `n + 1` buffer size including the trailing terminator.

Gate results:
- `coqc ../../mid/humaneval/p140_fix_spaces.v`: passed when run from `SeparationLogic/` with the repository `_CoqProject` load path.
- `check_spec_wellformed ../mid/humaneval/p140_fix_spaces.c`: blocked because `check_spec_wellformed` is not available on `PATH` in the current environment.
