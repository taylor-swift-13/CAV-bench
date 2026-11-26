RTE/UB audit:
- Added `INT_MIN < num && num <= INT_MAX` so the call to `abs(num)` satisfies the stub contract and avoids the `abs(INT_MIN)` overflow case.
- The loop only performs `% 10`, `/ 10`, comparisons, and bounded counter increments on the nonnegative value returned by `abs`; no division-by-zero, out-of-bounds access, or signed-overflow risk remains under the function precondition.
- Heap writes are bounded to the freshly allocated 2-cell array returned by `malloc_int_array(2)`.

Gate notes:
- No preexisting `../mid/humaneval/p155_even_odd_count.c` or `.v` existed.
- `check_spec_wellformed` is not available in this shell, and there is no same-directory executable next to `coqc` under that name, so the well-formedness gate could not be run here.
