# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260716_15292623420_p075_is_multiply_prime/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260716_15292623420_p075_is_multiply_prime/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260716_15292623420_p075_is_multiply_prime/logs/agent_last_message_20260716_152926.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
