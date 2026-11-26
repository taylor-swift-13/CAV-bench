# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260627_0024143207_p120_maximum/logs/agent_stderr_20260627_002414.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260627_0024143207_p120_maximum/logs/verify_audit.json:categories=contract_weakening,forbidden_import`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260627_0024143207_p120_maximum/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260627_0024143207_p120_maximum/logs/agent_last_message_20260627_002414.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
