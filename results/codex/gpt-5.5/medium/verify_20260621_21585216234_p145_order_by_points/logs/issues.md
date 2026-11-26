# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260621_21585216234_p145_order_by_points/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260621_21585216234_p145_order_by_points/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260621_21585216234_p145_order_by_points/logs/agent_last_message_20260621_215853.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
