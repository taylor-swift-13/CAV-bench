# Issues Log

## Intake

- case_name: verify_20260609_02463529557_p026_remove_duplicates
- target_function: p026_remove_duplicates
- proof_type: direct-proof
- current_phase: proof
- staged_c: QCP_examples/CAV/verify_20260609_02463529557_p026_remove_duplicates/verify_20260609_02463529557_p026_remove_duplicates.c
- staged_spec: SeparationLogic/examples/CAV/verify_20260609_02463529557_p026_remove_duplicates/deps/p026_remove_duplicates.v

## Audit Status

- symexec: passed
- deps coqc: passed
- goal coqc: passed
- proof_auto coqc: passed
- proof_manual coqc: passed after adding `proof_of_contains_entail_wit_2`
- goal_check coqc: failed on missing `proof_of_contains_return_wit_1`

## Blocker

- `contains_return_wit_1` requires proving `list_not_contains x_pre l` from preconditions that only mention the unrelated loop variable `x`.
- The generated proof context after `pre_process` contains no equality or relation connecting `x_pre` and `x`, so the obligation is not derivable from the current witness shape.
- This is a contract/witness mismatch and needs upstream decision before further proof work.

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260609_02463529557_p026_remove_duplicates/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260609_02463529557_p026_remove_duplicates/logs/agent_last_message_20260609_024635.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
