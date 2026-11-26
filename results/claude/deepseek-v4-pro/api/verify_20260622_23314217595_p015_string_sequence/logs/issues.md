# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260622_23314217595_p015_string_sequence/logs/agent_stderr_20260622_233142.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260622_23314217595_p015_string_sequence/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260622_23314217595_p015_string_sequence/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260622_23314217595_p015_string_sequence/logs/agent_last_message_20260622_233142.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
