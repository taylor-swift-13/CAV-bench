RTE/UB audit:
- Required `0 <= game_size < INT_MAX` and `0 <= guess_size < INT_MAX` so the loop bound and allocated length stay within signed-int range.
- Required `INT_MIN < game_l[i] - guess_l[i] <= INT_MAX` on the shared prefix to rule out signed-overflow in `diff = game[i] - guess[i]` and to exclude `abs(INT_MIN)`.
- Kept the explicit `data == 0` branch from the reference implementation unchanged even though the stub contract for `malloc_int_array` guarantees a non-null result.

Gate status:
- `coqc ../mid/humaneval/p152_compare.v` passed.
- Definition-only audit passed: no forbidden `Axiom`/`Hypothesis`/`Parameter`/`Conjecture`/`Variable`/`Admitted`/`Abort`.
- `check_spec_wellformed ../mid/humaneval/p152_compare.c` could not be executed in this shell because `check_spec_wellformed` is not installed or not on `PATH` (`/bin/bash: check_spec_wellformed: command not found`).
