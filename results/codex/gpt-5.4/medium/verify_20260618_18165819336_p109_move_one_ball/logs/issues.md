# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260618_18165819336_p109_move_one_ball/logs/verify_audit.json:categories=executable_c_changed,forbidden_import`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260618_18165819336_p109_move_one_ball/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260618_18165819336_p109_move_one_ball/logs/agent_last_message_20260618_181659.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
