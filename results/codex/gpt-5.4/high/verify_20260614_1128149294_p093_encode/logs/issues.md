# Execution Issues

## External Codex Failure

- Stage: `external-agent-run`
- Exit code: `-9`
- Stderr log: `/home/yangfp/CAV/C/CAV/output/verify_20260614_1128149294_p093_encode/logs/agent_stderr_20260614_112814.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260614_1128149294_p093_encode/logs/audit_check_coqc.log`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260614_1128149294_p093_encode/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260614_1128149294_p093_encode/logs/agent_last_message_20260614_112814.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
