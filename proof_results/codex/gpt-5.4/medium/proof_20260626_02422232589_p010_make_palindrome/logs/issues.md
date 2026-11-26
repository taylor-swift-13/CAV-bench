# Execution Issues

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260626_02422232589_p010_make_palindrome/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/proof_20260626_02422232589_p010_make_palindrome/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260626_02422232589_p010_make_palindrome/logs/agent_last_message_20260626_024223.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
