# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `generated_helper_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260613_15303922881_p073_smallest_change/coq/generated/debug_proof.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260613_15303922881_p073_smallest_change/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260613_15303922881_p073_smallest_change/logs/agent_last_message_20260613_153039.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
