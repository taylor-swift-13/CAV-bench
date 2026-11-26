RTE/UB audit:

- `arr_size` is constrained by `0 <= arr_size && arr_size < INT_MAX`, so `arr_size - 1 - i` stays within signed-int range for all loop iterations.
- `IntArray::full(arr, arr_size, lv)` with `Zlength(lv) == arr_size` supplies the read-only array ownership needed for both `arr[i]` and `arr[arr_size - 1 - i]`.
- `out` starts at `0` and increases by at most one per mirrored pair, so it cannot exceed `floor(arr_size / 2) < INT_MAX`; `out += 1` cannot overflow.

Spec/design fixes:

- Replaced the opaque relational postcondition `problem_73_spec(lv, __return)` with the direct mathematical equality `__return == smallest_change_count(lv)`.
- Rewrote the companion `.v` from an index-by-index recursive mirror of the C loop to a definition-only mismatch count over the left half and reversed right half of the list.

Gate notes:

- `coqc ../mid/humaneval/p073_smallest_change.v` passed.
- `check_spec_wellformed` was not available as a shell command in this environment, so that gate could not be executed directly.
