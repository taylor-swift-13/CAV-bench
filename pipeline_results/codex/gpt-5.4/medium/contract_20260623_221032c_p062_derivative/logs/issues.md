Float support limitation: the allowed `QCP_demos_LLM` docs/examples expose no builtin float-array predicate or float verification case. This contract therefore keeps the definition-only companion [`../mid/humaneval/p062_derivative.v`](../mid/humaneval/p062_derivative.v) with custom `float_array` and `poly_derivative_coeffs` definitions.

Retry fix for attempt 2: the previous ill-formed contract accessed fields of a by-value struct return as `__return.size` / `__return.data`. Based on the official examples, pointer-return fields are expressed with `__return -> field`, and the retry rewrites the postcondition to use `__return -> size` / `__return -> data` instead of taking fields from an rvalue. This is an inference from the failure mode plus the official examples, not a locally re-run QCP wellformed proof.

Verification-friendly rewrite preserved: the body still calls the given helper `malloc_float_array` instead of raw `malloc`, so the allocation contract remains explicit without changing the function-level behavior.

RTE/UB audit:
- `Require 0 <= xs_size && xs_size <= INT_MAX` excludes negative logical lengths and keeps `xs_size - 1` within signed-int range when `xs_size > 0`.
- The loop index satisfies `1 <= i && i < xs_size`, so `xs[i]` and `out.data[i - 1]` stay in bounds on the allocation-success path.
- `(float)i * xs[i]` is floating-point arithmetic, so this code path does not introduce signed-integer-overflow UB.

Local gate status for this retry:
- `coqc` on `../mid/humaneval/p062_derivative.v` passed.
- `cc -fsyntax-only -I QCP_examples/QCP_demos_LLM ../mid/humaneval/p062_derivative.c` passed.
- `check_spec_wellformed` is still not available in this shell `PATH`, so the exact QCP wellformed gate could not be re-run locally here.

Outstanding risk:
- The attempted fix targets the reported rvalue-field syntax failure directly, but the final `well_formed` result still depends on the external runner re-checking the updated `mid` C file.
