# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_07120230511_p014_all_prefixes/logs/verify_audit.json:categories=contract_weakening,executable_c_changed`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_07120230511_p014_all_prefixes/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260628_07120230511_p014_all_prefixes/logs/agent_last_message_20260628_071202.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
