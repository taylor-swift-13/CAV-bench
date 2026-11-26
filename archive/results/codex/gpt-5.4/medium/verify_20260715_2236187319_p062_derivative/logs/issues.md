# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260715_2236187319_p062_derivative/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260715_2236187319_p062_derivative/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260715_2236187319_p062_derivative/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260715_2236187319_p062_derivative/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260715_2236187319_p062_derivative/logs/agent_last_message_20260715_223618.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
