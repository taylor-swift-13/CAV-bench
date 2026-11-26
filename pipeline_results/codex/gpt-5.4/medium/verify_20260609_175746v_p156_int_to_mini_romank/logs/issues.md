# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/verify_20260609_175746v_p156_int_to_mini_romank/coq/generated/p156_int_to_mini_romank_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/verify_20260609_175746v_p156_int_to_mini_romank/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/pipeline_results/codex/gpt-5.4/medium/verify_20260609_175746v_p156_int_to_mini_romank/logs/agent_last_message_20260609_180307.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
