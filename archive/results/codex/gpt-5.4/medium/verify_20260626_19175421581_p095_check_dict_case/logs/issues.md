# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_19175421581_p095_check_dict_case/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_19175421581_p095_check_dict_case/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260626_19175421581_p095_check_dict_case/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260626_19175421581_p095_check_dict_case/logs/agent_last_message_20260626_191754.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
