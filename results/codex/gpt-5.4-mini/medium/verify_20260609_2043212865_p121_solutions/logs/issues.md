## Issues

- `run_audit.sh` now passes source-integrity and symexec after adding the loop invariant to `QCP_examples/CAV/verify_20260609_2043212865_p121_solutions/verify_20260609_2043212865_p121_solutions.c`.
- The audit still fails during `coqc` on `p121_solutions_goal.v`.
- Root cause: Coq reports `Required library p121_solutions matches several files in path` because the shared `-R examples SimpleC.EE` path contains two compiled libraries with the same basename:
  - `SeparationLogic/examples/CAV/verify_20260609_200301622_p121_solutions/deps/p121_solutions.vo`
  - `SeparationLogic/examples/CAV/verify_20260609_2043212865_p121_solutions/deps/p121_solutions.vo`
- This is an environment / stale-artifact collision, not a contract mismatch in the current case.
- The current case still needs a clean Coq path or removal of the stale unrelated compiled artifact before `coqc` can finish.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_2043212865_p121_solutions/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_2043212865_p121_solutions/logs/agent_last_message_20260609_204321.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
