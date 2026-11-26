`check_spec_wellformed` is not installed in the current environment, so the required QCP runner gate could not be executed.

RTE/UB audit result:
- The only relevant UB risk is signed overflow in `x + y`.
- The contract excludes it with `INT_MIN <= x + y && x + y <= INT_MAX`.

Additional local check:
- `cc -fsyntax-only ../mid/humaneval/p053_add.c` passed.
