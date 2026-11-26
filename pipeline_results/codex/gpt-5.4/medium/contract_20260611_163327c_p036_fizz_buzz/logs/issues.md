RTE/UB audit:
- Added `0 <= n && n <= 1000000000` to exclude negative-loop behavior mismatches and keep `count` within signed-int range under the reference implementation's repeated `count += 1`.

Gate status:
- `coqc ../mid/humaneval/p036_fizz_buzz.v`: passed.
- `check_spec_wellformed`: unavailable in this environment (`command not found`).
