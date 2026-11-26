Overflow audit: the loop multiplies a signed `int` by `10` repeatedly, so the contract requires `n <= 10` to exclude signed overflow UB. This keeps the largest result at `1800000000`, which fits in 32-bit signed `int`.

Environment note: the official `check_spec_wellformed` entrypoint is not installed as a shell command here, so the required runner gate could not be executed in this session.
