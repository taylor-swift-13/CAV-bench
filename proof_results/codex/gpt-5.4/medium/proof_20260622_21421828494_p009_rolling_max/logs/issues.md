# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260622_21421828494_p009_rolling_max/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/proof_20260622_21421828494_p009_rolling_max/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260622_21421828494_p009_rolling_max/logs/agent_last_message_20260622_214218.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
