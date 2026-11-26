# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_1116173951_p006_parse_nested_parens/logs/agent_stderr_20260703_111618.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_1116173951_p006_parse_nested_parens/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_1116173951_p006_parse_nested_parens/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_1116173951_p006_parse_nested_parens/logs/agent_last_message_20260703_111618.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
