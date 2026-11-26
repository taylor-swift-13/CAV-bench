# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_095505v_p096_count_up_to/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_095505v_p096_count_up_to/logs/verify_audit.json:categories=executable_c_changed`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_095505v_p096_count_up_to/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_095505v_p096_count_up_to/logs/agent_last_message_20260720_100027.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
