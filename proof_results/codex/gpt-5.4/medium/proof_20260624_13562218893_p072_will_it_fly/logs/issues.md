## Issues

- Proof stage only run completed on the frozen annotated C.
- `symexec` was run exactly once from `QualifiedCProgramming` and regenerated:
  - `p072_will_it_fly_goal.v`
  - `p072_will_it_fly_proof_auto.v`
  - `p072_will_it_fly_proof_manual.v`
  - `p072_will_it_fly_goal_check.v`
- Remaining manual witnesses after generation:
  - `proof_of_p072_will_it_fly_safety_wit_7`
  - `proof_of_p072_will_it_fly_entail_wit_1`
  - `proof_of_p072_will_it_fly_entail_wit_2`
  - `proof_of_p072_will_it_fly_return_wit_1`
  - `proof_of_p072_will_it_fly_return_wit_2`
  - `proof_of_p072_will_it_fly_return_wit_3`
- Main proof work:
  - used `sublist_split`, `sublist_single`, `sum_app`, `list_eq_ext`, `rev_nth`, and a local `fold_left` to `sum` bridge
  - no helper lemma, extra `Axiom`, or extra top-level definition was introduced
- Verification notes:
  - an intermediate compile attempt failed when `goal_check.v` was compiled in parallel with its dependencies; rerunning in the required sequential order fixed it
  - an equivalent `/tmp` compile harness was used to debug proof script issues without changing generated goal/proof files or deps
- Final audit:
  - official compile order passed: `deps -> goal -> proof_auto -> proof_manual -> goal_check`
  - `p072_will_it_fly_proof_manual.v` contains only the six witness lemmas above
  - no `Admitted.` or extra `Axiom` remain in the hand-written proof file
  - case `.aux` files were removed after compilation

Final Result: Success
