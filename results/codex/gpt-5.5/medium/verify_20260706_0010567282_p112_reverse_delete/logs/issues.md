# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_0010567282_p112_reverse_delete/logs/agent_stderr_20260706_001056.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_0010567282_p112_reverse_delete/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_0010567282_p112_reverse_delete/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260706_0010567282_p112_reverse_delete/logs/agent_last_message_20260706_001056.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
