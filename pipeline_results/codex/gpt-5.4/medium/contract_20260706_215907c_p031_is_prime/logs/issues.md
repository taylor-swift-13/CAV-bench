RTE/UB audit:
- The original boolean return was normalized to QCP-friendly `int` 0/1 form without changing the problem-level true/false semantics.
- No caller precondition is required beyond `emp`. The function handles all `long long` inputs.
- The loop guard was rewritten from `i * i <= n` to `i <= n / i` to remove signed-overflow risk in the original multiplication while preserving the intended primality test.
- `%` and `/` are only evaluated with `i >= 2`, so there is no division-by-zero path.
- `++i` cannot overflow because the loop only runs while `i <= n / i`, hence `i` stays below or equal to `sqrt(n)` for `n >= 2`.

Gate results:
- Official `check_spec_wellformed` gate could not be run in this environment because the command was unavailable (`check_spec_wellformed: command not found`).
- Fallback C syntax gate passed: `gcc -std=c11 -Wall -Werror -I QCP_examples/QCP_demos_LLM -c ../mid/humaneval/p031_is_prime.c`.
