# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260706_215907v_p036_fizz_buzz/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260706_215907v_p036_fizz_buzz/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260706_215907v_p036_fizz_buzz/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260706_215907v_p036_fizz_buzz/logs/agent_last_message_20260706_220729.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
