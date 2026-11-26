Spec verdict: Correct
Judge verdict: Pass

Precondition strength: Pass - The precondition restricts `number` to nonnegative finite `fp32` values whose truncation to `int` is safe, and for `fp32` it does not exclude any representable safe upper-bound case.
Precondition safety: Pass - Every admitted input avoids the undefined or out-of-range cast cases by requiring `trunc_to_int_z number = Some z` with `z < 2147483647`.
Postcondition strength: Pass - The postcondition fixes the result exactly as the input minus its truncated integer part, via explicit companion definitions rather than a mere range claim.
Soundness: Pass - The companion `.v` definitions match the C expression's intended cast-and-subtract semantics on the admitted input domain, and the semantic predicates are definition-only.
Parameter coverage: Pass - The contract fully constrains the only program input `number` and relates it directly to `__return`.
Path coverage: Pass - The function has a single execution path, and the sole postcondition covers that path completely.
Completeness: Pass - On the legal input domain captured by the precondition, the contract completely characterizes the function's effect.

Final Result: Success
