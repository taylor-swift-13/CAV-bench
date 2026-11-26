## Issues

- `Postcondition strength` / `Parameter coverage` / `Completeness` fail at `../mid/humaneval/p030_get_positive.c:16-18` and `../mid/humaneval/p030_get_positive.c:33-34`.
  The precondition acquires `has_int_permission(returnSize)`, and the implementation writes `*returnSize` at `../mid/humaneval/p030_get_positive.c:44`, but the postcondition never returns any spatial resource for `returnSize`. The contract describes the returned array length through `*returnSize`, yet it does not give the caller continued ownership/access to that output parameter as part of the post-state. That leaves a caller-visible part of the interface underspecified.

- No other semantic adequacy issue was identified in the returned-array value spec.
  The `idxs` witness plus strict monotonicity and full coverage of positive source indices is strong enough to characterize that `ys` is exactly the subsequence of positive elements of `xs` in source order.
