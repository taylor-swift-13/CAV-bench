# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260616_00541231700_p084_solve/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260616_00541231700_p084_solve/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_00541231700_p084_solve/logs/agent_last_message_20260616_005412.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
