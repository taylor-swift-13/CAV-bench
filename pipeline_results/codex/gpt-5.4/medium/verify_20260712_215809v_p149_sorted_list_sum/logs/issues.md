# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260712_215809v_p149_sorted_list_sum/logs/leakage_audit.json:categories=cav_workspace_glob`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260712_215809v_p149_sorted_list_sum/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260712_215809v_p149_sorted_list_sum/logs/agent_last_message_20260712_220535.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
