# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_0316337721_p146_specialFilter/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_0316337721_p146_specialFilter/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_0316337721_p146_specialFilter/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_0316337721_p146_specialFilter/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_0316337721_p146_specialFilter/logs/agent_last_message_20260720_031634.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
