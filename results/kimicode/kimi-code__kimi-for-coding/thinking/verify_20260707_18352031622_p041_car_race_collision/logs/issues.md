# Issues Log: p041_car_race_collision

## Case Summary
- Function: `car_race_collision(int n)`
- Location: `QCP_examples/CAV/verify_20260707_18352031622_p041_car_race_collision/verify_20260707_18352031622_p041_car_race_collision.c`
- Proof type: direct proof
- Spec deps: `SeparationLogic/examples/CAV/verify_20260707_18352031622_p041_car_race_collision/deps/p041_car_race_collision.v`

## Observed Issues and Resolution

### 1. Initial symexec generated empty `*_proof_auto.v` and admitted `*_proof_manual.v`
- **Phenomenon**: After running `symexec`, `p041_car_race_collision_proof_auto.v` contained only imports and no proofs, while `p041_car_race_collision_proof_manual.v` contained two admitted lemmas (`proof_of_car_race_collision_safety_wit_1` and `proof_of_car_race_collision_return_wit_1`).
- **Root cause**: QCP classified both the safety and return obligations as manual proof obligations because they involve arithmetic reasoning about `n * n` and the external spec predicate `problem_41_spec_z`.
- **Resolution**: Replaced `Admitted` with real proofs in `p041_car_race_collision_proof_manual.v`.

### 2. Return witness required unfolding `problem_41_spec_z`
- **Phenomenon**: The first attempt at `proof_of_car_race_collision_return_wit_1` using `entailer!` before unfolding the spec predicate failed with a tactic error.
- **Root cause**: `entailer!` could not automatically discharge `problem_41_spec_z n_pre (n_pre * n_pre)` because it is defined in terms of `Z.to_nat` and natural-number multiplication.
- **Resolution**: Added `unfold problem_41_spec_z, problem_41_spec.` before `entailer!.` so that the goal becomes a pure `Z.to_nat` equality, which `entailer!` then solves using `Z2Nat.inj_mul` and the hypothesis `0 <= n_pre`.

### 3. Safety witness was solved by `pre_process` alone
- **Phenomenon**: Initial attempts added extra tactics (`Left`, `entailer!`) after `pre_process` for `proof_of_car_race_collision_safety_wit_1`, resulting in "No such goal" errors.
- **Root cause**: `pre_process` already fully discharges the safety witness because the precondition `n_pre * n_pre <= INT_MAX` directly implies both bounds required by the safety VC.
- **Resolution**: Used `pre_process.` followed immediately by `Qed.` for the safety witness and its split goals.

### 4. Temporary proof probe file caused import-path issues
- **Phenomenon**: A temporary probe file placed under `.tmp/test_proof_manual.v` failed to import sibling `p041_car_race_collision_goal` because Coq resolves imports relative to the compiling file's logical prefix.
- **Resolution**: Removed the probe and performed proof iteration directly on the real `p041_car_race_collision_proof_manual.v` after confirming the file layout.

## Final Status
- `symexec` reaches end of function successfully.
- Dependency-ordered coqc sequence succeeds:
  1. `deps/p041_car_race_collision.v`
  2. `p041_car_race_collision_goal.v`
  3. `p041_car_race_collision_proof_auto.v`
  4. `p041_car_race_collision_proof_manual.v`
  5. `p041_car_race_collision_goal_check.v`
- `p041_car_race_collision_proof_manual.v` contains no `Admitted` or additional `Axiom`.
- No forbidden lemmas from `.agents/skills/verification-orchestrator/docs/forbidden_lemma.md` are used.
- C source integrity is preserved (normalized executable C matches the original).
- No remaining `.tmp` scratch or `.aux` files in the active case workspace.

Final Result: Success
