# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_08521519589_p119_match_parens/logs/agent_stderr_20260804_085215.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_08521519589_p119_match_parens/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_08521519589_p119_match_parens/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_08521519589_p119_match_parens/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_08521519589_p119_match_parens/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_08521519589_p119_match_parens/logs/agent_last_message_20260804_085215.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
