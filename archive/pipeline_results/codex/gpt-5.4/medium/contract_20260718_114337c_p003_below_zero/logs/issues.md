RTE/UB audit:
- Added a prefix-sum overflow precondition: for every prefix length `k` with `0 <= k <= operations_size`, `sum(sublist(0, k, l))` stays within `[INT_MIN, INT_MAX]`. This rules out signed overflow in `num += operations[i]`.
- Required `0 <= operations_size`, `Zlength(l) == operations_size`, and `IntArray::full(operations, operations_size, l)` to rule out negative lengths and out-of-bounds array reads.
- Gate execution note: `check_spec_wellformed ../mid/humaneval/p003_below_zero.c` could not be run because `check_spec_wellformed` is not installed in the current shell environment (`/bin/bash: check_spec_wellformed: command not found`).

No other issues encountered.
