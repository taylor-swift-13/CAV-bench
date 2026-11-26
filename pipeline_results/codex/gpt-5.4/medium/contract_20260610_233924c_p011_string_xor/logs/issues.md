RTE/UB audit:
- Strengthened the input length preconditions from `< INT_MAX` to `< INT_MAX - 1` for both input strings so the internal call `malloc_char_array(n + 1)` satisfies its stub contract for `n = min(strlen(a), strlen(b))`.
- Required every input character to be nonzero and to satisfy `is_bit_char`, matching the problem statement that both inputs consist only of `'0'` and `'1'`.

Gate status:
- `check_spec_wellformed`: not run; command not available from the current shell environment.
- `coqc ../mid/humaneval/p011_string_xor.v`: not run; `coqc` not available from the current shell environment.
