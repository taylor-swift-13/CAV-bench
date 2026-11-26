# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260623_12523011194_p026_remove_duplicates/logs/agent_stderr_20260623_125231.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/C/CAV/output/verify_20260623_12523011194_p026_remove_duplicates/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260623_12523011194_p026_remove_duplicates/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260623_12523011194_p026_remove_duplicates/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260623_12523011194_p026_remove_duplicates/logs/agent_last_message_20260623_125231.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
