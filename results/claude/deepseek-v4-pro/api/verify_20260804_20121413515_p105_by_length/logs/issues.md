# Execution Issues

## External Agent Failure

- Stage: `external-agent-run`
- Exit code: `1`
- Stderr log: `/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_20121413515_p105_by_length/logs/agent_stderr_20260804_201215.log`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_failed:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_20121413515_p105_by_length/logs/leakage_audit.json:categories=cav_parent_scan`
- Final result detail: `missing_metrics:/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_20121413515_p105_by_length/logs/metrics.md`
- Last message: `/home/yangfp/CAV/2.0.3/CAV-bench/output/verify_20260804_20121413515_p105_by_length/logs/agent_last_message_20260804_201215.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
