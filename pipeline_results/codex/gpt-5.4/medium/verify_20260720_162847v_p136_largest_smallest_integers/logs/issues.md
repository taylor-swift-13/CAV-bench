# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_162847v_p136_largest_smallest_integers/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_162847v_p136_largest_smallest_integers/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_162847v_p136_largest_smallest_integers/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_162847v_p136_largest_smallest_integers/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_162847v_p136_largest_smallest_integers/logs/agent_last_message_20260720_164944.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
