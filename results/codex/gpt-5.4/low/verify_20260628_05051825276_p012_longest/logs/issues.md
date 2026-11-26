# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_05051825276_p012_longest/logs/verify_audit.json:categories=contract_weakening,executable_c_changed,forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_05051825276_p012_longest/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260628_05051825276_p012_longest/logs/agent_last_message_20260628_050518.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
