# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260617_14481030080_p123_get_odd_collatz/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260617_14481030080_p123_get_odd_collatz/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260617_14481030080_p123_get_odd_collatz/logs/agent_last_message_20260617_144810.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
