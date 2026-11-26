## Issues

### 2026-06-29

- Initial `symexec` failed before annotation on `keys[k]` with:
  - `fatal error: Cannot derive the precondition of Memory Read.`
  - location: `QCP_examples/CAV/verify_20260629_04095926536_p095_check_dict_case/verify_20260629_04095926536_p095_check_dict_case.c:52:8`
- The target case matches `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c` structurally, but the initial annotation was too weak for the semantic proof goals.
- Annotation was strengthened to add:
  - outer loop `scan_state_z(rows, k, 0, islower, isupper)`
  - inner loop `scan_state_z(rows, k, i, islower, isupper)`
  - branch assertions for `invalid_char_seen_z` and `mixed_case_seen_z`
  - a success-path `rows_have_uniform_case_z` assertion was tried and then removed after it produced an over-strong bridge VC
- After the latest annotation update, `symexec` regenerated the goal set successfully, but `proof_manual.v` still needs real witness proofs.
- Current proof work is blocked on the regenerated manual obligations, especially the scan/return bridge lemmas and the char-array / pointer-array split witnesses.
- Reference cases consulted:
  - `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c`
  - `SeparationLogic/examples/QCP_demos_LLM/ptr_array2_strategy_proof.v`
  - `SeparationLogic/examples/QCP_demos_LLM/two_d_char_ptr_array_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `verify_audit_success:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_04095926536_p095_check_dict_case/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/DLC/CAV/output/verify_20260629_04095926536_p095_check_dict_case/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/DLC/CAV/output/verify_20260629_04095926536_p095_check_dict_case/logs/agent_last_message_20260629_040959.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
