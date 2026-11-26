RTE/UB audit:

- The only runtime-risking operation is signed integer multiplication in `n * n`.
- The contract requires `0 <= n && n <= 46340`, which excludes negative car counts and guarantees `n * n <= INT_MAX`, so the C implementation cannot overflow.
- The function has no pointer, array, division, shift, or allocation behavior.

Gate notes:

- `check_spec_wellformed ../mid/humaneval/p041_car_race_collision.c` could not be executed in this environment because `check_spec_wellformed` is not installed on `PATH`.
- Fallback C syntax gate `cc -fsyntax-only ../mid/humaneval/p041_car_race_collision.c` passed.
