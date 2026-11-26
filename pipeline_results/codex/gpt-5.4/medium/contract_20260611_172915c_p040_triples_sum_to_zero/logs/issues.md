RTE/UB audit:

- Added `0 <= l_size && l_size < INT_MAX` to keep loop counters and `i + 1` / `j + 1` in range.
- Added `(forall (idx: Z), (0 <= idx && idx < l_size) => -715827882 <= xs[idx] && xs[idx] <= 715827882)` to exclude signed-overflow UB in `l[i] + l[j] + l[k]`.
- `check_spec_wellformed` is not available on the current PATH, so the QCP runner gate could not be executed in this environment. As a fallback sanity check, `gcc -fsyntax-only ../mid/humaneval/p040_triples_sum_to_zero.c` passed.

No other issues encountered.
