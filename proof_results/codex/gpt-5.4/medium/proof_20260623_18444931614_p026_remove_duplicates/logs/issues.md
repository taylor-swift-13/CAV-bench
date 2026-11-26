# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260623_18444931614_p026_remove_duplicates/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/proof_20260623_18444931614_p026_remove_duplicates/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260623_18444931614_p026_remove_duplicates/logs/agent_last_message_20260623_184449.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
