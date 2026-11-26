# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260714_00575520804_p121_solutions/logs/agent_stderr_20260714_005755.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260714_00575520804_p121_solutions/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260714_00575520804_p121_solutions/logs/verify_audit.json:categories=proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260714_00575520804_p121_solutions/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260714_00575520804_p121_solutions/logs/agent_last_message_20260714_005755.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
