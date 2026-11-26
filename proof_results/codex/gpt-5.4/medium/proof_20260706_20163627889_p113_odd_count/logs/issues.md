# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_20163627889_p113_odd_count/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_20163627889_p113_odd_count/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_20163627889_p113_odd_count/logs/agent_last_message_20260706_201636.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
