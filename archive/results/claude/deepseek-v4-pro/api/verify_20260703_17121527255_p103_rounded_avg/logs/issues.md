# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_17121527255_p103_rounded_avg/logs/agent_stderr_20260703_171216.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_17121527255_p103_rounded_avg/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_17121527255_p103_rounded_avg/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_17121527255_p103_rounded_avg/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_17121527255_p103_rounded_avg/logs/agent_last_message_20260703_171216.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
