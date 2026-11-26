# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260625_17510027719_p140_fix_spaces/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/proof_20260625_17510027719_p140_fix_spaces/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260625_17510027719_p140_fix_spaces/logs/agent_last_message_20260625_175100.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
