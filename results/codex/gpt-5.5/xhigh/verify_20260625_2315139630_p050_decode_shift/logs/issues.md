# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260625_2315139630_p050_decode_shift/logs/agent_stderr_20260625_231513.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260625_2315139630_p050_decode_shift/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260625_2315139630_p050_decode_shift/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260625_2315139630_p050_decode_shift/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260625_2315139630_p050_decode_shift/logs/agent_last_message_20260625_231513.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
