# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260623_22330212246_p050_decode_shift/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/proof_20260623_22330212246_p050_decode_shift/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260623_22330212246_p050_decode_shift/logs/agent_last_message_20260623_223302.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
