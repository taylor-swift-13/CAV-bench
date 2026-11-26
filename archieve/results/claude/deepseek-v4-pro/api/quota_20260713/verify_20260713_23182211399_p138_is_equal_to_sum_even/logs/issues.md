# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260713_23182211399_p138_is_equal_to_sum_even/logs/agent_stderr_20260713_231822.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260713_23182211399_p138_is_equal_to_sum_even/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260713_23182211399_p138_is_equal_to_sum_even/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260713_23182211399_p138_is_equal_to_sum_even/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260713_23182211399_p138_is_equal_to_sum_even/logs/agent_last_message_20260713_231822.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
