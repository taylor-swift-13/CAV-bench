# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260629_23570710285_p014_all_prefixes/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260629_23570710285_p014_all_prefixes/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260629_23570710285_p014_all_prefixes/logs/agent_last_message_20260629_235707.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
