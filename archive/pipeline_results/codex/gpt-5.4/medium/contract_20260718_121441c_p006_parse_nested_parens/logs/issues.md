RTE/UB audit:

- Required `0 <= n < INT_MAX` from the string model so `strlen` fits in `int`, loop/index updates stay in range, and `malloc_int_array(n)` matches its stub contract.
- Restricted input characters to space, `'('`, and `')'`, and required `ValidNestedParensInput` so each non-empty group is a balanced parenthesis group with nonnegative prefix depth.
- The result array is allocated with capacity `n`; the postcondition returns the produced depths as the initialized prefix and keeps ownership of the full allocated buffer via an existential suffix.

Gate notes:

- `coqc ../mid/humaneval/p006_parse_nested_parens.v` passed after rewriting `split_groups` to a fuel-based structurally recursive definition.
- `check_spec_wellformed ../mid/humaneval/p006_parse_nested_parens.c` could not be run because `check_spec_wellformed` is not on `PATH` in this environment.
