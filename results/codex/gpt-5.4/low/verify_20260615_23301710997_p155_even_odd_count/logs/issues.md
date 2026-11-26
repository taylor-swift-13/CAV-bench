# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260615_23301710997_p155_even_odd_count/coq/generated/p155_even_odd_count_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260615_23301710997_p155_even_odd_count/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260615_23301710997_p155_even_odd_count/logs/agent_last_message_20260615_233017.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
