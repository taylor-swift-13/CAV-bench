# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260618_19160732211_p121_solutions/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260618_19160732211_p121_solutions/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260618_19160732211_p121_solutions/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260618_19160732211_p121_solutions/logs/agent_last_message_20260618_191607.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
