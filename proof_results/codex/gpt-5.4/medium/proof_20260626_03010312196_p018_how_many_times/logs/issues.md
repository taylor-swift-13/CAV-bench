# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260626_03010312196_p018_how_many_times/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/proof_20260626_03010312196_p018_how_many_times/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260626_03010312196_p018_how_many_times/logs/agent_last_message_20260626_030103.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
