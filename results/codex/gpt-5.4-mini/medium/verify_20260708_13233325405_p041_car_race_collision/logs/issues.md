# Issues

## 1. Manual proof skeleton contained placeholders

- Symptom: `p041_car_race_collision_proof_manual.v` initially contained `Abort`/`Admitted` placeholders for all four manual lemmas.
- Evidence: lines 24-59 in the current manual proof file now contain the repaired proofs; the earlier generated skeleton had the placeholders in those same locations.
- Fix: replaced the placeholders with real proofs:
  - `proof_of_car_race_collision_safety_wit_1_split_goal_1`
  - `proof_of_car_race_collision_safety_wit_1_split_goal_2`
  - `proof_of_car_race_collision_safety_wit_1`
  - `proof_of_car_race_collision_return_wit_1_split_goal_1`
  - `proof_of_car_race_collision_return_wit_1`
- Result: `coqc` now succeeds for `deps/p041_car_race_collision.v`, `p041_car_race_collision_goal.v`, `p041_car_race_collision_proof_auto.v`, `p041_car_race_collision_proof_manual.v`, and `p041_car_race_collision_goal_check.v`.

## 2. Forbidden-lemma scan

- Scan scope: `p041_car_race_collision_proof_manual.v` and `deps/p041_car_race_collision.v`
- Result: no forbidden lemma names were found in the manual proof file.
- Note: the staged `deps/p041_car_race_collision.v` file remains read-only and was not modified.

