# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_13152217875_p054_same_chars/logs/leakage_audit.json:categories=cav_parent_scan,other_cav_workspace_access`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_13152217875_p054_same_chars/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260719_13152217875_p054_same_chars/logs/agent_last_message_20260719_131522.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
