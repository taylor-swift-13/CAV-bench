`check_spec_wellformed ../mid/humaneval/p060_sum_to_n.c` could not be run because `check_spec_wellformed` is not installed in the current environment (`/bin/bash: line 1: check_spec_wellformed: command not found`).

RTE/UB audit for `p060_sum_to_n`:
- Added `0 <= n && n <= 46340` so `n + 1`, `n * (n + 1)`, and the final division result all stay within signed 32-bit `int` range.
- No pointers, array access, division-by-zero, or shifts are present.
