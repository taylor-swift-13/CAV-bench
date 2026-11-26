Contract rewrite notes:

- Rewrote the raw `FloatArray { data, size }` result into the verify-friendly QCP pattern `int *` + `int *returnSize`, following the dynamic-array result style used by `QCP_examples/QCP_demos_LLM/sortArray.c`.
- Specialized the element type from `float` to `int`, because within the allowed QCP docs/examples for this task only `IntArray` / `UIntArray` / `CharArray` builtin array support was available; no allowed float-array modeling reference was available.
- Replaced direct `malloc` handling with the verified helper-style declaration `malloc_int_array`; this best-effort contract does not preserve the raw reference implementation's explicit allocation-failure branch.

Gate notes:

- `check_spec_wellformed` was not available in `PATH`, so the required QCP wellformedness gate could not be executed from the current environment without reading forbidden repo scripts.
