# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260717_09212310442_p151_double_the_difference/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260717_09212310442_p151_double_the_difference/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260717_09212310442_p151_double_the_difference/logs/agent_last_message_20260717_092123.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
