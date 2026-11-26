# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_192526v_p155_even_odd_count/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_192526v_p155_even_odd_count/logs/verify_audit.json:categories=proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_192526v_p155_even_odd_count/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260720_192526v_p155_even_odd_count/logs/agent_last_message_20260720_193026.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
