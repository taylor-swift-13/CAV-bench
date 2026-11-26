RTE/UB audit:
- Rewrote the loop guard from `i * i <= n` to `i <= n / i` to avoid signed-overflow risk in the original multiplication while preserving the intended behavior for all inputs satisfying `2 <= n`.
- The contract requires `2 <= n`, which excludes division or modulo by zero in the loop body and keeps all executed divisions as `n / i` with `i >= 2`.
- No heap or pointer resources are involved.

Gate notes:
- `cc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p059_largest_prime_factor.c` passed.
- The contract-stage skill requires `check_spec_wellformed`, but no executable with that name or an obvious equivalent was available on `PATH` in this environment, so that gate could not be run here.
