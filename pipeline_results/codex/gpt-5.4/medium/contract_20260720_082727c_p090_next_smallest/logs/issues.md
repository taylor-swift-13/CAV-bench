RTE/UB audit:
- Required `0 <= lst_size <= INT_MAX` so the loop index and the `sort_int_array` size arguments stay within signed-int range.
- The function only reads `lst[i]` and `lst[i - 1]` under `1 <= i < lst_size`, so the array contract `Zlength(l) == lst_size` is sufficient to rule out out-of-bounds access.
- No arithmetic on element values is performed, so no extra element-range precondition was needed beyond `IntArray::full`.

Gate results:
- Pending `check_spec_wellformed`: command was not available on `PATH`.
- `coqc ../mid/humaneval/p090_next_smallest.v`: passed.

Spec fixes:
- Adjusted the main function postcondition to expose the in-place sorted output array, instead of incorrectly claiming the input array content was preserved.
