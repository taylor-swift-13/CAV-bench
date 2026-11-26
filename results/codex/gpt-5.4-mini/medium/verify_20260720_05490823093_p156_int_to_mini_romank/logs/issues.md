# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_05490823093_p156_int_to_mini_romank/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_05490823093_p156_int_to_mini_romank/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_05490823093_p156_int_to_mini_romank/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_05490823093_p156_int_to_mini_romank/logs/agent_last_message_20260720_054908.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
