# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260713_05173624168_p158_find_max/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260713_05173624168_p158_find_max/logs/verify_audit.json:categories=proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260713_05173624168_p158_find_max/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260713_05173624168_p158_find_max/logs/agent_last_message_20260713_051737.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
