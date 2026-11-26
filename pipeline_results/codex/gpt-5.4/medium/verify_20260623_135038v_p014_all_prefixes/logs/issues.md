# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/verify_20260623_135038v_p014_all_prefixes/logs/verify_audit.json:categories=contract_weakening,executable_c_changed`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/verify_20260623_135038v_p014_all_prefixes/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/verify_20260623_135038v_p014_all_prefixes/logs/agent_last_message_20260623_141456.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
