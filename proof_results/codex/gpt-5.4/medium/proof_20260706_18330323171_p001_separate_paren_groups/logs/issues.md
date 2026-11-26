# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_18330323171_p001_separate_paren_groups/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_18330323171_p001_separate_paren_groups/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260706_18330323171_p001_separate_paren_groups/logs/agent_last_message_20260706_183303.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
