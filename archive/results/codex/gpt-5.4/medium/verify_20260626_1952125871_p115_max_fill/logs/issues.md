# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_1952125871_p115_max_fill/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_1952125871_p115_max_fill/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_1952125871_p115_max_fill/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260626_1952125871_p115_max_fill/logs/agent_last_message_20260626_195212.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
