# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13472232761_p147_get_matrix_triples/logs/leakage_audit.json;verify_audit_failed:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13472232761_p147_get_matrix_triples/logs/verify_audit.json:categories=executable_c_changed,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13472232761_p147_get_matrix_triples/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV-bench/output/verify_20260712_13472232761_p147_get_matrix_triples/logs/agent_last_message_20260712_134722.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
