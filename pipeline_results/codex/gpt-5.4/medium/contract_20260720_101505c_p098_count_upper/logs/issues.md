RTE/UB audit:
- `s` is modeled as a valid zero-terminated char array by the precondition, so `strlen(s)` is safe.
- `n < INT_MAX` and `count` increases by at most once per loop iteration, so `count = count + 1` cannot overflow.
- The loop index satisfies `0 <= i < n` on each array read, so `s[i]` is in bounds.

Gate results:
- `coqc ../mid/humaneval/p098_count_upper.v` passed.
- `check_spec_wellformed ../mid/humaneval/p098_count_upper.c` could not be run in this shell because `check_spec_wellformed` is not installed (`/bin/bash: check_spec_wellformed: command not found`).

No other issues encountered.
