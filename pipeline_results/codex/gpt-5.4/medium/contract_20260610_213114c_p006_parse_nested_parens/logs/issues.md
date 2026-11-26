RTE/UB audit:
- `strlen` precondition requires a valid NUL-terminated char array with `0 <= len < INT_MAX` and nonzero payload bytes, so the call is memory-safe.
- `malloc_int_array(n)` is called with `n = strlen(paren_string)`, hence `0 <= n < INT_MAX`; the result buffer has capacity `n`, and the function writes at most one output integer per non-space input character group, so `out->size <= n`.
- Integer updates `level = level + 1`, `max_level`, `out->size = out->size + 1`, and loop index `i` stay within `INT_MAX` because `0 <= out->size, level, max_level, i <= n < INT_MAX`.

Gate results:
- `coqc $(tr '\n' ' ' < _CoqProject) ../mid/humaneval/p006_parse_nested_parens.v` passed.
- `check_spec_wellformed ../mid/humaneval/p006_parse_nested_parens.c` could not be executed in this environment because the command is not installed in `PATH`.

No contract-source issues were found in `../mid/humaneval/p006_parse_nested_parens.c` / `.v`; the existing companion `.v` already provides definition-only meanings for `problem_6_pre` and `problem_6_spec`.
