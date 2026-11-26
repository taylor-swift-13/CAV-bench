# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `generated_helper_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260615_18470213452_p063_fibfib/coq/generated/.tmp_probe_fibfib.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260615_18470213452_p063_fibfib/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_18470213452_p063_fibfib/logs/agent_last_message_20260615_184702.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
