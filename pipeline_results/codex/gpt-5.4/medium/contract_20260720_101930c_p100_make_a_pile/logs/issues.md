RTE/UB audit:
- Added `0 < n` because the task requires a positive number of levels and the function allocates an array of length `n`.
- Added `3 * n - 2 <= INT_MAX` to rule out signed overflow in `n + 2 * i` for the last loop iteration `i = n - 1`.
- `malloc_int_array(n)` is called under `size >= 0 && size < INT_MAX`; this follows from the function precondition.

Gate status:
- Attempted to locate `check_spec_wellformed`, but the command is not available in the current shell environment, so the well-formedness gate could not be executed here.

Result:
- Contract file written to `../mid/humaneval/p100_make_a_pile.c`.
- No companion `../mid/humaneval/p100_make_a_pile.v` was needed because the mathematical effect is stated directly in the C postcondition.
