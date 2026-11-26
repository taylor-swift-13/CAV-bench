- Sentinel audit: the reference C implementation initializes `min` to `100000` and `max` to `-100000`. To preserve that exact implementation without rewriting it, the companion input model constrains abstract inputs to the closed interval `[-100000, 100000]`.
- Float-model note: the current humaneval contract setup in this repo does not expose a builtin float-array predicate analogous to `IntArray::full`. This contract therefore follows the existing float-task pattern in `mid/humaneval`, using pure companion-model predicates plus `emp`.
- Struct-return syntax note: QCP rejected the previous attempt because the postcondition accessed by-value struct-return fields as `__return.size` / `__return.data`, which triggers `Cannot take the address of an rvalue`. This retry moves the computational contract to a pointer-return helper, removes `With`-bound helper witnesses from the final C surface, and leaves the public `FloatArray` wrapper with an existential mathematical postcondition that avoids direct field access.
- Gate availability: `coqc` and a plain C syntax check were run. `check_spec_wellformed` was not available as a callable command in the current environment, so that gate could not be executed directly.

## Contract Well-Formedness Failure

- Stage: `contract-wellformed-gate`
- Exit code: `30`
- Detail: `symexec did not start because the contract tried to read fields from a by-value struct return, triggering "Cannot take the address of an rvalue" before symbolic execution began.`

The retry removes all direct field accesses on `__return` from the by-value `FloatArray` function contract. The helper `p021_rescale_to_unit_data` now carries the success/failure split over the returned pointer, and the public wrapper no longer uses verify-stage annotations or `With` witnesses.

## Local Validation After Retry

- `gcc -fsyntax-only ../mid/humaneval/p021_rescale_to_unit.c`: passed
- `opam exec --switch qcp-8.20 -- coqc ../mid/humaneval/p021_rescale_to_unit.v`: passed
- `rg -n "Inv|Assert|which implies|where|With|__return\\.(data|size)" ../mid/humaneval/p021_rescale_to_unit.c`: no matches
- `rg -n "Axiom|Hypothesis|Parameter|Conjecture|Variable|Admitted|admit|Abort" ../mid/humaneval/p021_rescale_to_unit.v`: no matches
