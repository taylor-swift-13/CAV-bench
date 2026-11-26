# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260619_13310816503_p016_count_distinct_characters/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260619_13310816503_p016_count_distinct_characters/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260619_13310816503_p016_count_distinct_characters/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260619_13310816503_p016_count_distinct_characters/logs/agent_last_message_20260619_133108.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
