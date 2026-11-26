# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_08345029368_p041_car_race_collision/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_08345029368_p041_car_race_collision/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_08345029368_p041_car_race_collision/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_08345029368_p041_car_race_collision/logs/agent_last_message_20260712_083450.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
