# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260618_22283828947_p156_int_to_mini_romank/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260618_22283828947_p156_int_to_mini_romank/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260618_22283828947_p156_int_to_mini_romank/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260618_22283828947_p156_int_to_mini_romank/logs/agent_last_message_20260618_222838.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
