# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260615_2243408773_p163_generate_integers/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260615_2243408773_p163_generate_integers/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_2243408773_p163_generate_integers/logs/agent_last_message_20260615_224340.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
