# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260623_05081129764_p023_strlen/logs/agent_stderr_20260623_050812.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260623_05081129764_p023_strlen/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260623_05081129764_p023_strlen/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260623_05081129764_p023_strlen/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260623_05081129764_p023_strlen/logs/agent_last_message_20260623_050812.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
