# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260718_10404912744_p075_is_multiply_prime/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260718_10404912744_p075_is_multiply_prime/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260718_10404912744_p075_is_multiply_prime/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260718_10404912744_p075_is_multiply_prime/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260718_10404912744_p075_is_multiply_prime/logs/agent_last_message_20260718_104049.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
