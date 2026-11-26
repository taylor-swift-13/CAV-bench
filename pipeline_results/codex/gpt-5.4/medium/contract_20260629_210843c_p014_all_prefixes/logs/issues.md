RTE/UB audit:
- `Require string_length(str0) + 1 < INT_MAX` bounds the `strlen` result stored in `int`, every loop index `i`, each allocation size `i + 2`, and each `memcpy` length `i + 1`.
- `store(out_size, int, old_size)` is required so writing `*out_size = n` is defined.

Semantic-preserving rewrite:
- The raw reference returns a `StrArray { data, size }`. The contract-stage output uses `char **p014_all_prefixes(char *str, int *out_size)` so the same result pair is exposed without struct-return reasoning.

Gate status:
- `check_spec_wellformed` is not available in the current PATH, so the required runner well-formedness gate could not be executed in this environment.
- `gcc -fsyntax-only -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p014_all_prefixes.c` succeeds; the only warnings are expected libc builtin-signature conflicts for the explicit `strlen` and `memcpy` stubs.
