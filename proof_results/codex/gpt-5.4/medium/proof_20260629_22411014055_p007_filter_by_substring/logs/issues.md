## Issues

- `2026-06-29`: `symexec` succeeded on `QCP_examples/CAV/proof_20260629_22411014055_p007_filter_by_substring/proof_20260629_22411014055_p007_filter_by_substring.c`, so this is not an annotation or contract/executable mismatch blocker.
- Current proof blocker is in `SeparationLogic/examples/CAV/proof_20260629_22411014055_p007_filter_by_substring/p007_filter_by_substring_proof_manual.v` while proving `proof_of_filter_by_substring_entail_wit_2`.
- Exact failing shape after `CharPtrArray2.full_split_to_missing_i`:
  `StorePtrAsElement.storeA strings_pre i row_ptr ** CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)`
  must be converted into
  `(strings_pre + i * sizeof(PTR)) # Ptr |-> row_ptr ** store_string row_ptr (row_payload_z_7 (Znth i rows nil))`.
- The active partial proof already established the surrounding pure facts from `rows_well_formed_7`, but the remaining library-level decomposition is still unresolved.
- This is a proof engineering blocker, not a confirmed `contract_program_mismatch_blocker`.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/DLC/CAV/output/proof_20260629_22411014055_p007_filter_by_substring/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/proof_20260629_22411014055_p007_filter_by_substring/logs/agent_last_message_20260629_224110.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
