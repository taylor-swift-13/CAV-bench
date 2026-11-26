# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_143415v_p022_filter_integers/logs/leakage_audit.json:categories=cav_workspace_glob`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_143415v_p022_filter_integers/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260716_143415v_p022_filter_integers/logs/agent_last_message_20260716_145140.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
