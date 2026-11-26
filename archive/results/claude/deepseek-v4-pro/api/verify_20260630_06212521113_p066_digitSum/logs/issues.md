# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_06212521113_p066_digitSum/logs/agent_stderr_20260630_062126.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_06212521113_p066_digitSum/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_06212521113_p066_digitSum/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_06212521113_p066_digitSum/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260630_06212521113_p066_digitSum/logs/agent_last_message_20260630_062126.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
