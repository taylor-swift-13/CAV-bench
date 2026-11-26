# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/verify_20260619_1255412937_p011_string_xor/logs/verify_audit.json:categories=contract_weakening,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260619_1255412937_p011_string_xor/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260619_1255412937_p011_string_xor/logs/agent_last_message_20260619_125541.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
