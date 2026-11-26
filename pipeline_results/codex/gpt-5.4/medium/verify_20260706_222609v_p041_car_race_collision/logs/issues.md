# Issues

## 2026-07-06

- Runner-declared `proof-only` snapshot was not fully staged in the active Coq directory at start: `p041_car_race_collision_goal.v`, `p041_car_race_collision_proof_auto.v`, `p041_car_race_collision_proof_manual.v`, and `p041_car_race_collision_goal_check.v` were absent. To make the active mirror compilable, I regenerated them once with the exact case `symexec` command from the prompt, then restricted edits to `p041_car_race_collision_proof_manual.v`.
- Manual proof work was limited to `SeparationLogic/examples/CAV/verify_20260706_222609v_p041_car_race_collision/p041_car_race_collision_proof_manual.v`. The two split safety obligations and the combined safety witness all discharge with `pre_process`.
- Final dependency-ordered `coqc` sequence passed for `p041_car_race_collision_goal.v`, `p041_car_race_collision_proof_auto.v`, `p041_car_race_collision_proof_manual.v`, and `p041_car_race_collision_goal_check.v`.
- Forbidden-lemma scan on `p041_car_race_collision_proof_manual.v` returned no matches.
- `Admitted` / `Axiom` review on hand-written files passed: `p041_car_race_collision_proof_manual.v` contains no `Admitted` or extra `Axiom`. Remaining `Admitted` in `p041_car_race_collision_proof_auto.v` and `Axiom` declarations in `p041_car_race_collision_goal.v` are generator-owned and expected by QCP.
- Current-session cleanup note: current-case `.aux` files were deleted. A runtime-managed `logs/.tmp` synthetic mount directory may still be visible while the Codex session is alive; attempts to remove it hit a busy mount under `.tmp/.agents`. This is session infrastructure, not a proof artifact.
- Reference examples/docs actually consulted for this case:
  - `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_proof_manual.v`
  - `QCP_examples/QCP_demos_LLM/simple_arith/abs.c`
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/simple_arith/Always_pos_proof_manual.v`
