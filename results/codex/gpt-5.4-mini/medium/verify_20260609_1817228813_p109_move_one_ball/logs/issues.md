# Issues

## Current Status

- `symexec` now reaches end-of-file for `p109_move_one_ball.c` after adding the loop invariant on `i` / `num`.
- `run_audit.sh` still fails at the `goal_check` compile stage.

## Blocking Problems

- `p109_move_one_ball_proof_manual.v` is not yet complete.
- The manual proof currently needs proofs for the missing witnesses:
  - `proof_of_p109_move_one_ball_safety_wit_5`
  - `proof_of_p109_move_one_ball_safety_wit_12`
  - `proof_of_p109_move_one_ball_entail_wit_1`
  - `proof_of_p109_move_one_ball_entail_wit_2_1`
  - `proof_of_p109_move_one_ball_entail_wit_2_2`
  - `proof_of_p109_move_one_ball_return_wit_1`
  - `proof_of_p109_move_one_ball_return_wit_2`
  - `proof_of_p109_move_one_ball_return_wit_3`
  - `proof_of_p109_move_one_ball_return_wit_4`
- The workspace also had a load-path collision on `p109_move_one_ball.vo` from another staged case. I moved the conflicting generated `.vo` into that case's `.tmp/loadpath_conflict_backup/` to keep the current compile path from being ambiguous.

## Last Observed Failure

- `coqc` of `p109_move_one_ball_proof_manual.v` failed while trying to resolve the imported `p109_move_one_ball` / `p109_move_one_ball_goal` libraries after the load-path collision was introduced.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_1817228813_p109_move_one_ball/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_1817228813_p109_move_one_ball/logs/agent_last_message_20260609_181722.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
