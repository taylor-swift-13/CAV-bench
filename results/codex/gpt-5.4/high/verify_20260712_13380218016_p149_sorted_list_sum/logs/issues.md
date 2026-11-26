# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13380218016_p149_sorted_list_sum/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13380218016_p149_sorted_list_sum/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13380218016_p149_sorted_list_sum/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13380218016_p149_sorted_list_sum/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13380218016_p149_sorted_list_sum/logs/agent_last_message_20260712_133802.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
