# Issues

- `coqc` is blocked by a loadpath ambiguity for `p122_add_elements`.
- The conflicting library basename is already present in another case workspace:
  - `SeparationLogic/examples/CAV/verify_20260609_20441219575_p122_add_elements/deps/p122_add_elements.vo`
- Current case files were updated and the manual proof progressed to the return witness, but compilation cannot finish until the duplicate `p122_add_elements.vo` is removed or the loadpath is otherwise isolated.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_20321225402_p122_add_elements/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_20321225402_p122_add_elements/logs/agent_last_message_20260609_203212.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
