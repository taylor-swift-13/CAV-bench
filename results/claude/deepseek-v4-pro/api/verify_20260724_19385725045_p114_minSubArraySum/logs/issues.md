# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260724_19385725045_p114_minSubArraySum/logs/agent_stderr_20260724_193858.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260724_19385725045_p114_minSubArraySum/logs/leakage_audit.json:categories=cav_workspace_glob,other_cav_workspace_access`
- Final result detail: `missing_metrics:/home/yangfp/CAV/main/CAV-bench/output/verify_20260724_19385725045_p114_minSubArraySum/logs/metrics.md`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260724_19385725045_p114_minSubArraySum/logs/agent_last_message_20260724_193858.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
