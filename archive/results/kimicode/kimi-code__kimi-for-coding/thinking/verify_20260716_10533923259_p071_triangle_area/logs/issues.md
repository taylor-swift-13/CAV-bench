# Issues: p071_triangle_area

## Summary
No contract/program mismatch. The staged annotation already matched the intended
semantics (return `16*area^2` for valid triangles, `-1` otherwise). The only
remaining work was to discharge the manual VC obligations in
`p071_triangle_area_proof_manual.v`.

## Issues encountered

1. **Generated `p071_triangle_area_proof_manual.v` contained only placeholders**
   - Symexec produced `Proof. Abort.` for split-goal diagnostics and
     `Proof. Admitted.` for the parent obligations that belong in the manual
     file.
   - These were not real proofs, so the dependency-ordered Coq final-check
     sequence could not succeed.

2. **Linear `lia` alone could not solve the nonlinear product bounds**
   - Safety witnesses 28–30 require bounds on the full Heron radicand product
     `(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c)`.
   - `lia` failed with a witness error on these goals.
   - Fix: after `entailer!`, unfold `problem_71_pre_z` and `heron_radicand_71_z`
     and solve with `tauto`, because the required bounds are exactly present in
     the precondition.

3. **Return witnesses require a disjunctive spec proof**
   - `problem_71_spec_z` is a disjunction: either the triangle is valid and the
     output equals the radicand, or it is invalid and the output is `-1`.
   - For the valid path (return_wit_1) we select the left disjunct and prove the
     equality by computation/reflexivity.
   - For each invalid path (return_wit_2–7) we select the right disjunct and
     derive `~ valid_triangle_71_z` from the failing triangle inequality or
     non-positive side premise.

## Resolution
All 15 manual obligations were discharged and the full QCP final-check sequence
completed:

- `deps/p071_triangle_area.v` compiled.
- `p071_triangle_area_goal.v` compiled.
- `p071_triangle_area_proof_auto.v` compiled.
- `p071_triangle_area_proof_manual.v` compiled with no `Admitted.`/`Abort.`.
- `p071_triangle_area_goal_check.v` compiled.

Final Result: Success
