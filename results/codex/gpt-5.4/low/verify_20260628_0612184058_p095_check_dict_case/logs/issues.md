# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_0612184058_p095_check_dict_case/logs/verify_audit.json:categories=executable_c_changed,forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260628_0612184058_p095_check_dict_case/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260628_0612184058_p095_check_dict_case/logs/agent_last_message_20260628_061218.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
