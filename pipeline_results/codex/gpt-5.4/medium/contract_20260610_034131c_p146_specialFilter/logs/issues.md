# Contract Issues

- RTE/UB audit: required `0 <= nums_size < INT_MAX` so the loop index `i` and counter `num` stay within signed `int` range, and `IntArray::full(nums, nums_size, lv)` provides valid in-bounds reads for `nums[i]`.
- Arithmetic audit: `nums[i] % 10`, `first % 2`, and repeated `first /= 10` are only executed on `int` values and do not introduce division-by-zero or signed overflow for this program shape.
- Verification-friendly changes: none beyond adding the function contract and a definition-only Coq spec file.
- Gate results: `check_spec_wellformed = well_formed`, `.v` definition-only scan passed, and `coqc` compiled `mid/humaneval/p146_specialFilter.v` successfully.
