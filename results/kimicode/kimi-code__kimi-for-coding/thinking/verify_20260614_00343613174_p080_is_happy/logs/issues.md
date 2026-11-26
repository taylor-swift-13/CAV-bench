# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `75`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260614_00343613174_p080_is_happy/logs/agent_stderr_20260614_003436.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260614_00343613174_p080_is_happy/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_00343613174_p080_is_happy/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_00343613174_p080_is_happy/logs/agent_last_message_20260614_003436.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
