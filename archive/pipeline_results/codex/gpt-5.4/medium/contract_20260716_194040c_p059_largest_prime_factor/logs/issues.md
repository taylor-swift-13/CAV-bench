RTE/UB audit:
- Added `1 < n` because the function assumes a nontrivial composite input.
- Added composite-input precondition `exists p, 2 <= p && p < n && n % p == 0`.
- Added `n <= 2147395600` to prevent signed-overflow UB in the loop guard `i * i <= n`.

Gate checks:
- `gcc -fsyntax-only -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p059_largest_prime_factor.c` passed.
- Official contract gate `check_spec_wellformed` could not be run because the executable is not exposed in this environment (`which -a check_spec_wellformed` found nothing; `whereis check_spec_wellformed` returned no path).
