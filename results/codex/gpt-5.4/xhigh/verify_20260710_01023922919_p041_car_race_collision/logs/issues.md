# Issues

## Resolved

- Symexec ran to file end on the staged C without any annotation changes.
- Generated `p041_car_race_collision_proof_manual.v` contained two real manual obligations:
  - `car_race_collision_safety_wit_1_split_goal_2`
  - `car_race_collision_return_wit_1_split_goal_1`
- The return-spec proof needed an explicit `dump_pre_spatial` before unfolding `problem_41_spec_z` / `problem_41_spec` and rewriting with `Z2Nat.inj_mul`.
- `car_race_collision_return_wit_1` also needed `split_pure_spatial` plus `cancel emp` before the same pure proof.
- A transient `proof_auto.v` compile failure occurred when goal/proof_auto were compiled concurrently during exploration; rerunning the dependency order sequentially fixed it. Final acceptance sequence was rerun strictly as `deps -> goal -> proof_auto -> proof_manual -> goal_check`.

## Reference Paths Read

- `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- `SeparationLogic/examples/QCP_demos_LLM/simple_arith/add_proof_manual.v`
- `tutorial/T3-assertion-and-invariant.md`

## Final State

- No C edits were required.
- `p041_car_race_collision_proof_manual.v` has no `Admitted`.
- Forbidden lemma scan on `p041_car_race_collision_proof_manual.v` found no hits.
- Current case `.aux` files were removed after final compilation.

Final Result: Success
