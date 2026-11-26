RTE/UB audit:
- `0 <= N <= 10000` bounds all integer computations. Decimal digit sum is at most `36`, so `sum`, `num`, `bits`, `total`, and loop indices stay well within `int` range.
- `malloc_char_array` is called only with sizes `2` or `total + 1`, and `1 <= total + 1 <= 7`.
- The zero-fill loop writes indices `0..total` into an allocation of size `total + 1`, and the binary-write loop writes indices `0..total - 1`.

Gate failures and fixes:
- `check_spec_wellformed ../mid/humaneval/p084_solve.c` could not be run because `check_spec_wellformed` is not installed in this environment (`/bin/bash: check_spec_wellformed: command not found`).
- `coqc ../mid/humaneval/p084_solve.v` passed.
- `gcc -fsyntax-only -I. ../mid/humaneval/p084_solve.c` passed.
