1. Problem statement vs. reference implementation mismatch:
   The markdown says the area should be rounded to 2 decimal points, but the reference C implementation returns the direct square-root result from Heron's formula and does not round. The contract preserves the reference implementation semantics and records this mismatch for upstream review.

2. Requested annotation-filling doc paths were absent in this checkout:
   The exact files named under `.agents/skills/annotation-filling/docs/` were not present.
   Fallback docs used from the same allowed directory:
   `annotation-guide.md`, `pure-proposition-predicates.md`, `array-string-guide.md`, `qcp-reference-guide.md`, and `branch-control-annotation.md`.

3. Retry fix for the prior wellformedness failures:
   The previous retries failed because the C contracts mentioned floating-point literals directly in annotation-visible arithmetic, which triggered QCP type-unification errors (`fp32` vs `Z`, `real` vs `Z`, `fp64` vs `real`).
   The current contract removes those literals from the C annotations:
   - `he_external_pow` now uses the required stub shape `Ensure he_pow_spec(x, y, __return)`.
   - `p071_triangle_area` now uses `Ensure triangle_result(a, b, c, __return)`.
   - The companion `../mid/humaneval/p071_triangle_area.v` defines `he_pow_spec`, `triangle_valid`, `triangle_area_result`, and `triangle_result` as definition-only Coq terms.

4. RTE/UB audit for the preserved reference implementation:
   The contract intentionally preserves the raw implementation.
   Invalid triangles return `-1.0f`.
   Valid triangles compute Heron's expression and delegate the square-root semantics to `he_external_pow`.
   No extra positivity precondition was added on `a`, `b`, or `c`; the contract follows the implementation's own validity test.

5. Local gate status from this shell:
   Completed checks:
   - `coqc ../mid/humaneval/p071_triangle_area.v`: passed
   - `gcc -fsyntax-only -IQCP_examples/QCP_demos_LLM ../mid/humaneval/p071_triangle_area.c`: passed
   - mid C verify-stage annotation ban scan: passed
   - companion `.v` definition-only scan: passed
   - `../output/contract_20260716_004051c_p071_triangle_area/logs/contract_annotation_gate.log`: passed
   - `../output/contract_20260716_004051c_p071_triangle_area/logs/contract_include_gate.log`: passed

6. Remaining blocker:
   The exact `check_spec_wellformed` / `symexec` binaries are not available from this shell (`type -a` and `whereis -b` return no runnable path), so I could not rerun the canonical QCP wellformed gate directly from this surface.
   The contract was rewritten specifically to remove the previously reported annotation type mismatches, but canonical gate confirmation is still pending an environment where that runner is installed.
