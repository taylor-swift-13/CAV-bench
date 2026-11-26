# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_21145719285_p112_reverse_delete/logs/agent_stderr_20260804_211457.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_21145719285_p112_reverse_delete/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_21145719285_p112_reverse_delete/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_21145719285_p112_reverse_delete/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_21145719285_p112_reverse_delete/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_21145719285_p112_reverse_delete/logs/agent_last_message_20260804_211457.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
