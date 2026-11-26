# Issues

## Manual proof obligations

- Symptom: initial `p041_car_race_collision_proof_manual.v` contained `Admitted` for `proof_of_car_race_collision_safety_wit_1` and `proof_of_car_race_collision_return_wit_1`.
- Diagnosis: VC checking classified both obligations as proofable pure arithmetic/spec proof gaps. No annotation, external contract, or deps change was required.
- Resolution:
  - `proof_of_car_race_collision_safety_wit_1` is discharged by `pre_process`.
  - `proof_of_car_race_collision_return_wit_1` is discharged by `pre_process`, trivial spatial split/cancel, unfolding the numeric spec, and `Z2Nat.inj_mul`.
- Verification:
  - Symexec finished successfully on the active C file.
  - Dependency-ordered `coqc` succeeded for the staged dep, goal, proof_auto, proof_manual, and goal_check files.
  - Manual/spec scan found no `Admitted.` or extra `Axiom`.
  - Forbidden lemma scan found no forbidden lemma usage.

## Notes

- No contract_program_mismatch_blocker was found.
- No annotation changes were made.
- No helper lemmas or common-case formal-lib changes were needed.
