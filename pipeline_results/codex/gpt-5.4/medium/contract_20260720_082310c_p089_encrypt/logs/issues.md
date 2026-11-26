RTE/UB audit:
- Added `n + 1 < INT_MAX` to the target function precondition so the `malloc_char_array(n + 1)` stub call is within its contract.
- Restricted input bytes to lowercase ASCII `97..122`; this makes `(s[i] + 4 - 97) % 26 + 97` stay in-range and match the intended rotated-alphabet semantics.
- Kept the required no-zero side condition for the input string model.

Gate results:
- `coqc ../mid/humaneval/p089_encrypt.v`: passed.
- `check_spec_wellformed ../mid/humaneval/p089_encrypt.c`: could not run because `check_spec_wellformed` is not available in the current shell environment (`command not found`).
