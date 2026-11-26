# Contract Issues

- RTE/UB audit:
  `arr` is required by `IntArray::full(arr, arr_size, lv)`, so the pointer is valid for reads over the full array.
- RTE/UB audit:
  `1 <= k <= arr_size` guarantees the loop index range `0 <= i < k` stays within the allocated array bounds.
- RTE/UB audit:
  `1 <= arr_size < INT_MAX` keeps the `int` loop counter and `i++` update in range for all reachable iterations.
- RTE/UB audit:
  `list_int_range(lv)` constrains all logical array elements to machine `int` range.
- RTE/UB audit:
  `filtered_prefix_sum_bounded(lv, k)` requires every intermediate qualifying-prefix sum up to `k` to stay within `[INT_MIN, INT_MAX]`, excluding signed-overflow in `s += arr[i]`.
- Gate result:
  `check_spec_wellformed` returned `well_formed`.
- Gate result:
  `p122_add_elements.v` is definition-only and `coqc` compiled it successfully.

No issues encountered.
