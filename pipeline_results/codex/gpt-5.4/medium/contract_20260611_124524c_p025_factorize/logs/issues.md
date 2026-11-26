RTE/UB audit:

- Added `Require 2 <= n && n < INT_MAX` so `malloc_int_array(n)` respects its stub precondition, the loop condition `i <= n / i` never divides by zero, and the final write `data[out->size] = n` stays within the allocated buffer because the factor count is bounded by `n` for `n >= 2`.
- The returned array is specified as an initialized prefix `IntArray::seg(out_data, 0, out_size, factors)` plus an uninitialized suffix `IntArray::undef_seg(out_data, out_size, n)` to preserve ownership of the full allocation produced by `malloc_int_array(n)`.

Gate notes:

- `check_spec_wellformed` is not available on `PATH` in this environment (`command not found`).
- `.v` passed a definition-only grep check: no `Axiom`, `Hypothesis`, `Parameter`, `Conjecture`, `Variable`, `Admitted`, `admit`, or `Abort`.
- `coqc ../mid/humaneval/p025_factorize.v` succeeded.
