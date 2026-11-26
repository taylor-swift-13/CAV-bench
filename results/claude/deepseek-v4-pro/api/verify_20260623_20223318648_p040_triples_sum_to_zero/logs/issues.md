# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260623_20223318648_p040_triples_sum_to_zero/logs/agent_stderr_20260623_202233.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260623_20223318648_p040_triples_sum_to_zero/logs/verify_audit.json:categories=executable_c_changed,forbidden_import`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260623_20223318648_p040_triples_sum_to_zero/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260623_20223318648_p040_triples_sum_to_zero/logs/agent_last_message_20260623_202233.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
