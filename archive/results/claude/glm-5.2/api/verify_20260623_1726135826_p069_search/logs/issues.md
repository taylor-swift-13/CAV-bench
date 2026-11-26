# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260623_1726135826_p069_search/logs/agent_stderr_20260623_172613.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260623_1726135826_p069_search/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260623_1726135826_p069_search/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260623_1726135826_p069_search/logs/agent_last_message_20260623_172613.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
