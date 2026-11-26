# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_12245512617_p076_is_simple_power/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260609_12245512617_p076_is_simple_power/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_12245512617_p076_is_simple_power/logs/agent_last_message_20260609_122456.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
