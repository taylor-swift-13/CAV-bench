RTE/UB audit:
- Added `0 <= l1_size`, `0 <= l2_size`, `l1_size < INT_MAX`, and `l2_size < INT_MAX` to rule out negative lengths and overflow in loop increments and `output_size + 1`.
- Kept array ownership explicit with `IntArray::full` for both inputs and the returned buffer.

Verification-friendly rewrite:
- Initialized the whole output buffer to `0` before the main scan so the later `sort_int_array` call can consume a fully initialized array as required by its contract. This does not change the mathematical result because only the prefix of length `out->size` is semantically returned.

Environment issue:
- `check_spec_wellformed` is not available in the current shell PATH, so that gate could not be executed here.
