# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260617_1728174530_p096_count_up_to/coq/generated/p096_count_up_to_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260617_1728174530_p096_count_up_to/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260617_1728174530_p096_count_up_to/logs/agent_last_message_20260617_172817.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
