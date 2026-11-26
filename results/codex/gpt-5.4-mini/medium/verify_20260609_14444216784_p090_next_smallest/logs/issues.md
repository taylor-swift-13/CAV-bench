# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260609_14444216784_p090_next_smallest/logs/agent_stderr_20260609_144442.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `source_integrity_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_14444216784_p090_next_smallest/logs/source_integrity_gate.log;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_14444216784_p090_next_smallest/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260609_14444216784_p090_next_smallest/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_14444216784_p090_next_smallest/logs/agent_last_message_20260609_144442.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
