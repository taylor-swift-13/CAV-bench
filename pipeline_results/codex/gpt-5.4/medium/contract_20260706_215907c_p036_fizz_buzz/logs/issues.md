RTE/UB audit:
- `% 11`, `% 13`, `% 10`, and `/ 10` are safe because all divisors are nonzero.
- `i` starts at `0` and only increments while `i < n`; even when `n == INT_MAX`, the last increment reaches `INT_MAX` without overflow.
- `q` is copied from a nonnegative `i` and decreases by division toward `0`, so the inner loop arithmetic is safe.
- `count += 1` is the only remaining signed-overflow risk. The function contract requires `fizz_buzz_count_36(n) <= INT_MAX`, which bounds the final and intermediate counts.

Gate results:
- `coqc ../mid/humaneval/p036_fizz_buzz.v` passed.
- Definition-only scan for forbidden Coq placeholders passed.
- `gcc -fsyntax-only -I../mid/humaneval ../mid/humaneval/p036_fizz_buzz.c` passed.
- `check_spec_wellformed ../mid/humaneval/p036_fizz_buzz.c` could not run because `check_spec_wellformed` is not available in the current environment.
