# issues

## issue 1: manual return witnesses were left as `Admitted`

- symptom:
  `SeparationLogic/examples/CAV/verify_20260618_2029314042_p138_is_equal_to_sum_even/p138_is_equal_to_sum_even_proof_manual.v` contained three unfinished return witness proofs after symexec.
- location:
  `p138_is_equal_to_sum_even_proof_manual.v`
- fix:
  Replaced the three `Admitted` proofs with direct proofs from `problem_138_spec`.
  `return_wit_1` and `return_wit_3` needed a bridge between generated C remainder facts and the spec's mathematical modulo fact.

## issue 2: generated VC used C remainder `%` while spec used `mod`

- symptom:
  `proof_manual.v` compilation failed because the VC hypotheses used `n_pre % 2` (`Z.rem`) while `problem_138_spec` used `n mod 2`.
- key error:
  `Heven : n_pre mod 2 = 0` did not directly match `H : n_pre % 2 <> 0` / `H0 : n_pre % 2 = 0`.
- fix:
  Used `Z.rem_mod_eq_0` to bridge `Z.rem` and `mod` at remainder zero.

## issue 3: logs temporary directory is environment-managed

- symptom:
  `SeparationLogic/examples/CAV/verify_20260618_2029314042_p138_is_equal_to_sum_even/logs/.tmp` contains active `.codex`/sandbox mount state and could not be fully removed with normal cleanup.
- detail:
  File cleanup for case-local `.aux` files succeeded, but removing `logs/.tmp` failed with `Device or resource busy` on `logs/.tmp/.codex`.
- status:
  Left as-is because it is execution-environment state rather than case proof output.

Reference case read:
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

Final Result: Success
