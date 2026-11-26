# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_05492220133_p042_incr_list/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260609_05492220133_p042_incr_list/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_05492220133_p042_incr_list/logs/agent_last_message_20260609_061838.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
