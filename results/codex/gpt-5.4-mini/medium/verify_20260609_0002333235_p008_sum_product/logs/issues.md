# Issues

## Blocker: return witness is not provable as generated

- File: `SeparationLogic/examples/CAV/verify_20260609_0002333235_p008_sum_product/p008_sum_product_goal.v`
- Witness: `proof_of_p008_sum_product_return_wit_1`
- Problem: the theorem requires proving `IntArray.full numbers0 numbers_size0 lv` from a context that only contains `IntArray.full numbers_pre numbers_size_pre lv` and `numbers_size_pre = numbers_size0`.
- Evidence: `IntArray.full` is address-sensitive in `SeparationLogic/SeparationLogic/ArrayLib.v` and `ArrayLibCore.v`; there is no hypothesis linking `numbers0` and `numbers_pre` in the return witness goal.
- Result: the generated VC is stronger than the available premises, so the witness is not provable by a manual proof without changing the contract / generated VC shape.

## Consequence

- `p008_sum_product_proof_manual.v` cannot be completed to a clean final state under the current generated theorem.
- This is a `contract_program_mismatch_blocker`, not a missing lemma or tactic issue.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `source_integrity_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_0002333235_p008_sum_product/logs/source_integrity_gate.log;audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_0002333235_p008_sum_product/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_0002333235_p008_sum_product/logs/agent_last_message_20260609_000233.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
