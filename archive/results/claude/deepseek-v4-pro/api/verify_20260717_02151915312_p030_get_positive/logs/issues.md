# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `124`
- Stderr log: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_02151915312_p030_get_positive/logs/agent_stderr_20260717_021519.log`
- Detail: `external agent run exceeded remaining timeout budget of 5399 seconds`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_02151915312_p030_get_positive/logs/leakage_audit.json:categories=cav_parent_scan,other_cav_workspace_access`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_02151915312_p030_get_positive/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.4/CAV-bench/output/verify_20260717_02151915312_p030_get_positive/logs/agent_last_message_20260717_021519.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
