# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260620_02001510804_p009_rolling_max/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260620_02001510804_p009_rolling_max/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260620_02001510804_p009_rolling_max/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260620_02001510804_p009_rolling_max/logs/agent_last_message_20260620_020015.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
