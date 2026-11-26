# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_11383628378_p160_do_algebra/logs/leakage_audit.json:categories=cav_workspace_glob,ground_truth_access`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_11383628378_p160_do_algebra/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_11383628378_p160_do_algebra/logs/agent_last_message_20260712_113836.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
