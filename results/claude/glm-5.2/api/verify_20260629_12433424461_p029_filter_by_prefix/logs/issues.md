# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV/output/verify_20260629_12433424461_p029_filter_by_prefix/logs/agent_stderr_20260629_124335.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_12433424461_p029_filter_by_prefix/logs/verify_audit.json:categories=executable_c_changed,forbidden_import`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_12433424461_p029_filter_by_prefix/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260629_12433424461_p029_filter_by_prefix/logs/agent_last_message_20260629_124335.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
