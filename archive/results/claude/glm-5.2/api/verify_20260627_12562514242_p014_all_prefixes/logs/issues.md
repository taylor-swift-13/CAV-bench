# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/DLC/CAV/output/verify_20260627_12562514242_p014_all_prefixes/logs/agent_stderr_20260627_125626.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260627_12562514242_p014_all_prefixes/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260627_12562514242_p014_all_prefixes/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/DLC/CAV/output/verify_20260627_12562514242_p014_all_prefixes/logs/metrics.md`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260627_12562514242_p014_all_prefixes/logs/agent_last_message_20260627_125626.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
