# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_14134719920_p063_fibfib/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_14134719920_p063_fibfib/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_14134719920_p063_fibfib/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_14134719920_p063_fibfib/logs/agent_last_message_20260630_141348.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
