# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260717_09281511105_p133_sum_squares/logs/verify_audit.json:categories=proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260717_09281511105_p133_sum_squares/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/proof_20260717_09281511105_p133_sum_squares/logs/agent_last_message_20260717_092815.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
