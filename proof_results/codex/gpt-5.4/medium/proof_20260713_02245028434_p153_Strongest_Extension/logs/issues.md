# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260713_02245028434_p153_Strongest_Extension/logs/verify_audit.json:categories=proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260713_02245028434_p153_Strongest_Extension/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/proof_20260713_02245028434_p153_Strongest_Extension/logs/agent_last_message_20260713_022450.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
