# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260630_01355715598_p158_find_max/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260630_01355715598_p158_find_max/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260630_01355715598_p158_find_max/logs/agent_last_message_20260630_013557.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
