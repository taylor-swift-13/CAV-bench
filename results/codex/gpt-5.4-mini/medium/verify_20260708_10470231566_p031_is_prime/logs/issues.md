# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_10470231566_p031_is_prime/logs/agent_stderr_20260708_104702.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_10470231566_p031_is_prime/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_10470231566_p031_is_prime/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_10470231566_p031_is_prime/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260708_10470231566_p031_is_prime/logs/agent_last_message_20260708_104702.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
