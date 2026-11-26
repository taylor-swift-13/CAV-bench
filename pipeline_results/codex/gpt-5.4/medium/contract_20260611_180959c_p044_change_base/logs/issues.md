RTE/UB audit:

- Added `0 <= x && 2 <= base && base < 10` to exclude division by zero, non-terminating `t = t / base` for `base <= 1`, and the negative-input path that would return an uninitialized one-byte string.
- Under that precondition, `x % base` stays in `[0, base - 1]`, so `48 + (x % base)` is within ASCII digit range and within signed-int range.
- `malloc_char_array(total + 1)` is called with a positive size because `x > 0` implies `digits >= 1`, and the `x == 0` branch uses size `2`.
- `check_spec_wellformed` could not be run because the command is not installed in the current environment (`/bin/bash: check_spec_wellformed: command not found`).
