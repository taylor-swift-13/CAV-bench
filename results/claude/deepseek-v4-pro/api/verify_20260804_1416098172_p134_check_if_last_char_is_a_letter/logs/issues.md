# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_1416098172_p134_check_if_last_char_is_a_letter/logs/agent_stderr_20260804_141609.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_1416098172_p134_check_if_last_char_is_a_letter/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_1416098172_p134_check_if_last_char_is_a_letter/logs/verify_audit.json:categories=missing_target_generated_artifact`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_1416098172_p134_check_if_last_char_is_a_letter/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260804_1416098172_p134_check_if_last_char_is_a_letter/logs/agent_last_message_20260804_141609.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
