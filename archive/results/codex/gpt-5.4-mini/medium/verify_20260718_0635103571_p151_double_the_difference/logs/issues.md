# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260718_0635103571_p151_double_the_difference/logs/leakage_audit.json:categories=other_cav_workspace_access`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260718_0635103571_p151_double_the_difference/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260718_0635103571_p151_double_the_difference/logs/agent_last_message_20260718_063511.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
