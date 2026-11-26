# Issues for p045_triangle_area

## Issue 1: proof_manual.v contained Abort and Admitted
- **Status**: Resolved
- **Location**: `p045_triangle_area_proof_manual.v`
- **Description**: The symexec-generated proof_manual.v had `Proof. Abort.` for `proof_of_triangle_area_return_wit_1_split_goal_1` and `Proof. Admitted.` for `proof_of_triangle_area_return_wit_1`.
- **Resolution**: Replaced with real proofs.
  - `proof_of_triangle_area_return_wit_1_split_goal_1`: Proved by unfolding the definition and using `reflexivity` since `problem_45_spec_twice_z a_pre h_pre (a_pre * h_pre)` expands to `(a_pre * h_pre) = (a_pre * h_pre)`.
  - `proof_of_triangle_area_return_wit_1`: The goal is a disjunction `(forall..., TT && emp |-- "P" && emp) \/ (forall..., TT && emp |-- "P" && emp)`. Both disjuncts are identical. Proved by `left`, `intros`, `pre_process` which resolves the trivial separation logic entailment `TT && emp |-- "P" && emp`.

## Issue 2: proof_auto.v contains Admitted for safety witness
- **Status**: Noted (not actionable per CAV rules)
- **Location**: `p045_triangle_area_proof_auto.v`
- **Description**: The QCP auto-prover left `Admitted` for `proof_of_triangle_area_safety_wit_1` (the integer overflow safety check). The CAV verify skill forbids editing `proof_auto.v`. The safety condition is mathematically provable (with `0 <= a <= 46340` and `0 <= h <= 46340`, the product ≤ 2,147,395,600 < INT_MAX), but the auto-prover did not handle it.
- **Resolution**: Per CAV rules, `proof_auto.v` is auto-generated and must not be edited. The manual proof burden is only in `proof_manual.v`.

## Compilation chain
All five files compile successfully in dependency order:
1. `deps/p045_triangle_area.v` - OK
2. `p045_triangle_area_goal.v` - OK
3. `p045_triangle_area_proof_auto.v` - OK (with Admitted, per CAV rules)
4. `p045_triangle_area_proof_manual.v` - OK (real proofs, no Admitted/Abort)
5. `p045_triangle_area_goal_check.v` - OK