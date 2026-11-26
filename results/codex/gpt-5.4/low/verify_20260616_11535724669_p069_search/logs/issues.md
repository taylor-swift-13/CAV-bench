# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260616_11535724669_p069_search/coq/generated/p069_search_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260616_11535724669_p069_search/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_11535724669_p069_search/logs/agent_last_message_20260616_115357.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
