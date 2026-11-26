# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260619_14135622423_p017_parse_music/logs/agent_stderr_20260619_141356.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260619_14135622423_p017_parse_music/logs/verify_audit.json:categories=contract_weakening`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260619_14135622423_p017_parse_music/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260619_14135622423_p017_parse_music/logs/agent_last_message_20260619_141356.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
