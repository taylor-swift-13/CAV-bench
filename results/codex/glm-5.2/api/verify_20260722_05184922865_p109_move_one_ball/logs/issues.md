# Issues Log — p109_move_one_ball

## Case Overview
- **Case**: p109_move_one_ball (direct proof)
- **Target function**: `p109_move_one_ball` — counts cyclic descents to determine if array can be sorted by right-shift rotations
- **Input C**: `QCP_examples/CAV/verify_20260722_05184922865_p109_move_one_ball/verify_20260722_05184922865_p109_move_one_ball.c`
- **Deps spec**: `deps/p109_move_one_ball.v` (read-only, defines `count_descents_prefix`, `cyclic_descents`, `problem_109_spec`, `descents_int_range`, `problem_109_pre`)

## Issue 1: Missing loop invariant
- **Symptom**: symexec failed with `Error: Lack of assertions in some paths for the loop!` at line 36
- **Root cause**: The pre-staged annotation had no `Inv Assert` for the `for` loop
- **Fix**: Added loop invariant expressing `num == count_descents_prefix(i, input_l)` plus `@pre` bridges, range constraints, `descents_int_range(input_l)`, and `IntArray::full` resource
- **Key insight**: `descents_int_range(input_l)` must be in the invariant to discharge overflow safety VCs (`safety_wit_5`, `safety_wit_12`) after the loop — without it, the post-loop VCs cannot access the range precondition

## Issue 2: proof_manual.v pre-created empty
- **Symptom**: symexec warned `manual proof file not updated. file open failed or file already exists`
- **Root cause**: Runner pre-created an empty `proof_manual.v`; symexec refuses to overwrite
- **Fix**: Deleted the empty file and re-ran symexec to generate the proper manual VC stubs

## Manual VC Proofs (9 total)
All proofs use inline tactics only (no helper lemmas, no forbidden definitions):

1. **safety_wit_5** — overflow check `num+1 <= INT_MAX` in loop body (descent case). Uses `descents_int_range` universal quantifier instantiated at `i`.
2. **safety_wit_12** — overflow check `num+1 <= INT_MAX` at wrap-around. Uses `cyclic_descents` unfolding + `descents_int_range` range bound.
3. **entail_wit_1** — loop entry invariant. Auto-proved by `pre_process` (computes `count_descents_prefix(1, l) = 0`).
4. **entail_wit_2_1** — loop step (descent). Proves `count_descents_prefix(i+1, l) = count_descents_prefix(i, l) + 1` via `Z.to_nat` arithmetic and `cbn [count_descents_prefix_nat]`.
5. **entail_wit_2_2** — loop step (non-descent). Same step equation, if-branch = 0.
6. **return_wit_1** — `result=0` when `num >= 2` and no wrap-around descent. Unfolds `cyclic_descents`, if-branch = 0.
7. **return_wit_2** — `result=0` when `num+1 >= 2` and wrap-around descent. if-branch = 1.
8. **return_wit_3** — `result=1` when `num < 2` and no wrap-around descent.
9. **return_wit_4** — `result=1` when `num+1 < 2` and wrap-around descent.

## Key proof technique
- `count_descents_prefix` step equation proved inline via `assert`: unfold to `count_descents_prefix_nat`, use `Z2Nat.inj_add` + `Nat.add_1_r` to get `S (Z.to_nat i)`, destruct on `Z.to_nat i`, use `Z2Nat.id` to bridge `Z.of_nat` and `Z.to_nat`.
- `cbn [count_descents_prefix_nat]` used instead of `simpl` to avoid over-simplifying `Z.of_nat` terms.
- `match goal with H : arr_size_pre = Zlength input_l |- _ => rewrite <- H end` pattern used to unify `arr_size_pre` and `Zlength input_l` before `lia`.

## Final Status
- symexec: success
- deps → goal → proof_auto → proof_manual → goal_check: all compile
- No `Admitted` or extra `Axiom` in `proof_manual.v`
- No forbidden top-level definitions in `proof_manual.v`
- Original C program and function contract unchanged

## Reference examples consulted
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — annotation pattern for `Inv Assert` with `IntArray::full`
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v` — QCP proof tactics (`pre_process`, `split_pure_spatial`, `cancel`, `split_pures`, `dump_pre_spatial`)
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md` — tactic reference

Final Result: Success
