# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_12190532331_p018_how_many_times/logs/leakage_audit.json:categories=other_cav_workspace_access`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_12190532331_p018_how_many_times/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_12190532331_p018_how_many_times/logs/agent_last_message_20260719_121906.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
