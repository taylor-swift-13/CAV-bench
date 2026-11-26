RTE/UB audit:
- `arr_size` is constrained to `1 <= arr_size <= 1000`.
- `k` is constrained to `0 <= k <= arr_size`.
- Input elements are constrained to `-1000 <= l[i] <= 1000`.
- `malloc_int_array` is only called with `0`, `arr_size`, or `k`, all within `0 <= size < INT_MAX`.
- Copy loop index range `0 <= i < arr_size` makes both `arr[i]` and `tmp[i]` in-bounds.
- Extraction loop index range `0 <= i < k` plus `k <= arr_size` makes `arr_size - k + i` and `i` in-bounds.
- No arithmetic in the implementation can overflow under these bounds.

Gate results:
- `coqc ../mid/humaneval/p120_maximum.v`: passed.
- `check_spec_wellformed ../mid/humaneval/p120_maximum.c`: could not run because `check_spec_wellformed` is not available in the current environment (`command not found`).

Fixes performed:
- Wrote a definition-only companion `p120_maximum.v` for `sort_int_array_spec` and `p120_maximum_spec`.
- Adjusted the Coq `sorted_nondecreasing` definition to a structurally recursive form so plain `coqc` succeeds.
