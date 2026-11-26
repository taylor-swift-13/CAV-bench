# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_15282330947_p030_get_positive/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_15282330947_p030_get_positive/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_15282330947_p030_get_positive/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_15282330947_p030_get_positive/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_15282330947_p030_get_positive/logs/agent_last_message_20260717_152823.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
