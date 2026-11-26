# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260615_19430014551_p064_vowels_count/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260615_19430014551_p064_vowels_count/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_19430014551_p064_vowels_count/logs/agent_last_message_20260615_194300.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
