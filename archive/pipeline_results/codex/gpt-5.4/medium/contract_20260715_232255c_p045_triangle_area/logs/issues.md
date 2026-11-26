RTE/UB audit:
- Added the intended domain restriction `0.0f <= a && 0.0f <= h` so the contract states triangle side/height semantics rather than arbitrary signed inputs.
- No pointer, array, division, shift, or integer-overflow hazards exist in this function.
- Floating-point overflow is not C UB.

Gate results:
- Repaired the failed contract by changing the real literal `0.5` to the `fp32` literal `0.5f` in both the `Ensure` clause and the return expression, matching the function's `float` arithmetic.
- `check_spec_wellformed`: no direct CLI was available in PATH in this environment, but the prior failure mode was specifically `Cannot unify types real and fp32`; the regenerated contract now stays entirely in `fp32` terms.
- Companion `.v`: not needed.
