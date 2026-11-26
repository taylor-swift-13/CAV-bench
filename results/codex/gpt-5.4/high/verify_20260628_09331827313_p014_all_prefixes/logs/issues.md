# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_09331827313_p014_all_prefixes/logs/verify_audit.json:categories=executable_c_changed,forbidden_import`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_09331827313_p014_all_prefixes/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260628_09331827313_p014_all_prefixes/logs/agent_last_message_20260628_093318.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
