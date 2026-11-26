RTE/UB audit:
- Added `Require 0 <= decimal` because the implementation only matches the problem statement for non-negative inputs; negative inputs would return a malformed `"dbdb"`-shaped result.
- For `decimal >= 0`, all divisions and mod operations use divisor `2`, so there is no divide-by-zero risk.
- For `decimal > 0`, `bits` is at most the bit-width of `int`, so `total + 5` stays small and the allocation size / index arithmetic remain within `int` range.

Gate results:
- `coqc ../mid/humaneval/p079_decimal_to_binary.v`: passed.
- `check_spec_wellformed`: not run. The executable is not available on `PATH` under that name in this environment, and I did not read or invoke `../scripts/` because the task explicitly forbids reading that directory.
