# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_1129256563_p012_longest/logs/agent_stderr_20260708_112926.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_1129256563_p012_longest/logs/verify_audit.json:categories=contract_weakening,executable_c_changed,forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_1129256563_p012_longest/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_1129256563_p012_longest/logs/agent_last_message_20260708_112926.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
