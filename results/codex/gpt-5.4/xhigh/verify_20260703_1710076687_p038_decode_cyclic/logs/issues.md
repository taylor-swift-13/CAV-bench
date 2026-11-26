# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_1710076687_p038_decode_cyclic/logs/agent_stderr_20260703_171008.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_1710076687_p038_decode_cyclic/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_1710076687_p038_decode_cyclic/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV-bench/output/verify_20260703_1710076687_p038_decode_cyclic/logs/agent_last_message_20260703_171008.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
