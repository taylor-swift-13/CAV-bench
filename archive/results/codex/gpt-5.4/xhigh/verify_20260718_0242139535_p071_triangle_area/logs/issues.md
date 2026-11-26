# Issues

## 1. Generated manual proof skeleton contained unresolved obligations

- Symptom: `SeparationLogic/examples/CAV/verify_20260718_0242139535_p071_triangle_area/p071_triangle_area_proof_manual.v` was generated with `Abort.` split-goal placeholders and `Admitted.` main witness proofs for:
  - `triangle_area_safety_wit_{10,11,12,19,20,28,29,30}`
  - `triangle_area_return_wit_{1,2,3,4,5,6,7}`
- Resolution: replaced every staged `Abort.` / `Admitted.` in `p071_triangle_area_proof_manual.v` with real proofs. The final proofs are pure arithmetic/spec proofs over `problem_71_pre_z`, `problem_71_spec_z`, `valid_triangle_71_z`, and `heron_radicand_71_z`.

## 2. `pre_process` did not normalize every lower-bound goal the same way

- Symptom: some lower-bound safety split goals closed immediately after `pre_process`, while others still required explicit entailment discharge and precondition unfolding.
- Observed compile/debug failures:
  - `line 28`: `Tactic failure: Cannot find witness.` when using plain `lia` too early on `proof_of_triangle_area_safety_wit_10_split_goal_1`
  - `line 145`: incomplete proof in `proof_of_triangle_area_safety_wit_28`
- Resolution:
  - upper-bound safety split goals were proved with `pre_process; entailer!; unfold problem_71_pre_z ...; lia`
  - `triangle_area_safety_wit_28_split_goal_2` and `triangle_area_safety_wit_29_split_goal_2` also needed explicit `entailer!` plus precondition unfolding
  - combined product-bound witnesses (`triangle_area_safety_wit_28`, `triangle_area_safety_wit_29`, `triangle_area_safety_wit_30`) required proving all remaining pure subgoals after `entailer!`

## 3. Return proofs needed explicit spec-branch construction

- Symptom: `triangle_area_return_wit_1` could not be discharged by `lia` alone because the valid-triangle branch includes both:
  - a conjunction proving `valid_triangle_71_z`
  - a definitional equality to `heron_radicand_71_z`
- Resolution:
  - `triangle_area_return_wit_1*` was proved by constructing the left spec branch explicitly and using `reflexivity` for the radicand equality
  - `triangle_area_return_wit_{2..7}*` were proved by constructing the invalid-triangle branch explicitly and contradicting `valid_triangle_71_z` with the active branch condition

## References Read

- `tutorial/T4-1 在规约或断言中使用数学函数和谓词.md`
- `SeparationLogic/examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`
- `SeparationLogic/examples/LLM_bench/Algorithms/sort_point/sort_point_proof_manual.v`
- `SeparationLogic/examples/LLM_bench/Algorithms/discretize/discretize_proof_manual.v`

## Final Checks

- Symexec passed for `QCP_examples/CAV/verify_20260718_0242139535_p071_triangle_area/verify_20260718_0242139535_p071_triangle_area.c`
- Ordered compilation passed:
  - `deps/p071_triangle_area.v`
  - `p071_triangle_area_goal.v`
  - `p071_triangle_area_proof_auto.v`
  - `p071_triangle_area_proof_manual.v`
  - `p071_triangle_area_goal_check.v`
- `rg -n '\\bAdmitted\\.|\\bAbort\\.'` found no matches in:
  - `p071_triangle_area_proof_manual.v`
  - `deps/p071_triangle_area.v`
- Forbidden-lemma scan found no matches in `p071_triangle_area_proof_manual.v` or `deps/p071_triangle_area.v`

Final Result: Success
