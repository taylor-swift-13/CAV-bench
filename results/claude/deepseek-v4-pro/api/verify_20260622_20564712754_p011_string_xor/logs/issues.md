# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260622_20564712754_p011_string_xor/logs/agent_stderr_20260622_205648.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260622_20564712754_p011_string_xor/logs/verify_audit.json:categories=contract_weakening`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260622_20564712754_p011_string_xor/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260622_20564712754_p011_string_xor/logs/agent_last_message_20260622_205648.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
