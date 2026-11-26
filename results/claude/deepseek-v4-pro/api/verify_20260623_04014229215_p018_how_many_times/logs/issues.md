# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260623_04014229215_p018_how_many_times/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260623_04014229215_p018_how_many_times/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260623_04014229215_p018_how_many_times/logs/agent_last_message_20260623_040143.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
