# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260609_1041108037_p066_digitSum/logs/agent_stderr_20260609_104110.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_1041108037_p066_digitSum/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260609_1041108037_p066_digitSum/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_1041108037_p066_digitSum/logs/agent_last_message_20260609_104110.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
