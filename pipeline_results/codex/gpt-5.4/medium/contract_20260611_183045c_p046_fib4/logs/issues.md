RTE/UB audit:
- Added `0 <= n <= 35` to exclude negative inputs and signed `int` overflow in the loop recurrence `a + b + c + d`.
- Computed the largest safe index under 32-bit signed `int`: `p046_fib4(35) = 1385860764`, while `p046_fib4(36) = 2671332512 > INT_MAX`.

Gate notes:
- `check_spec_wellformed` is not available on `PATH` in this environment, including after `eval "$(opam env)"`, so that gate could not be executed directly here.
- `coqc ../mid/humaneval/p046_fib4.v` passed after rewriting the companion definition from an ill-formed 4-step structural recursion to a primitive-recursive sliding-window definition.
