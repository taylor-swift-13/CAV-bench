# Issues

## Manual return witnesses

- Symptom: `p102_choose_num_proof_manual.v` was generated with five admitted return witnesses: `proof_of_p102_choose_num_return_wit_1` through `proof_of_p102_choose_num_return_wit_5`.
- Location: `SeparationLogic/examples/CAV/verify_20260620_22394019816_p102_choose_num/p102_choose_num_proof_manual.v`.
- Root cause: the function contract uses `problem_102_spec`, whose parity condition is expressed with `Z.even`; generated C `%` branch facts use `Z.rem`.
- Resolution: replaced all five `Admitted.` bodies with real Rocq proofs. The proofs bridge nonnegative `Z.rem` facts to `Z.modulo` using `Z.rem_mod_nonneg`, then derive the relevant `Z.even`/`Z.odd` facts and discharge the max-even or no-even cases.
- Final status: resolved.

## Checks

- Symexec reached the end of `p102_choose_num`.
- Dependency-ordered Coq compilation passed for the staged spec, goal, proof_auto, proof_manual, and goal_check files.
- `p102_choose_num_proof_manual.v` contains no `Admitted.` and no local `Axiom`; it contains only the five manual witness lemmas.
- No `common_case_formal_lib` exists for this case, so the frozen lib prefix is empty and no helper migration was needed.
