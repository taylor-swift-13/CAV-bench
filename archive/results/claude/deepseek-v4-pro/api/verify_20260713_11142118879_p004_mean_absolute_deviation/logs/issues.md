# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_11142118879_p004_mean_absolute_deviation/logs/agent_stderr_20260713_111421.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_11142118879_p004_mean_absolute_deviation/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_11142118879_p004_mean_absolute_deviation/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_11142118879_p004_mean_absolute_deviation/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260713_11142118879_p004_mean_absolute_deviation/logs/agent_last_message_20260713_111421.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
