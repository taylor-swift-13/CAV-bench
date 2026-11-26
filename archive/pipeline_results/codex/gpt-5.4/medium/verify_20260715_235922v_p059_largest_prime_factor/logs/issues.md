# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260715_235922v_p059_largest_prime_factor/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260715_235922v_p059_largest_prime_factor/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260715_235922v_p059_largest_prime_factor/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260715_235922v_p059_largest_prime_factor/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/pipeline_results/codex/gpt-5.4/medium/verify_20260715_235922v_p059_largest_prime_factor/logs/agent_last_message_20260716_000439.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
