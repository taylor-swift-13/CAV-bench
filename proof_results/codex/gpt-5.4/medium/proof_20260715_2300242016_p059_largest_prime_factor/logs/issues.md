# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260715_2300242016_p059_largest_prime_factor/logs/verify_audit.json:categories=proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260715_2300242016_p059_largest_prime_factor/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260715_2300242016_p059_largest_prime_factor/logs/agent_last_message_20260715_230025.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
