# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_19540619781_p158_find_max/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_19540619781_p158_find_max/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_19540619781_p158_find_max/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260629_19540619781_p158_find_max/logs/agent_last_message_20260629_195407.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
