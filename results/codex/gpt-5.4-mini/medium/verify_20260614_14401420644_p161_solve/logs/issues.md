# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260614_14401420644_p161_solve/coq/generated/p161_solve_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_14401420644_p161_solve/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_14401420644_p161_solve/logs/agent_last_message_20260614_144014.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
