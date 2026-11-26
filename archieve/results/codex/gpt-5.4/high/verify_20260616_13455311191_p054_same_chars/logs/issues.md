# Execution Issues

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `proof_manual_has_obligations:/home/yangfp/CAV/C/CAV/output/verify_20260616_13455311191_p054_same_chars/coq/generated/p054_same_chars_proof_manual.v`
- Final result detail: `missing_metrics:/home/yangfp/CAV/C/CAV/output/verify_20260616_13455311191_p054_same_chars/logs/metrics.md`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260616_13455311191_p054_same_chars/logs/agent_last_message_20260616_134553.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
