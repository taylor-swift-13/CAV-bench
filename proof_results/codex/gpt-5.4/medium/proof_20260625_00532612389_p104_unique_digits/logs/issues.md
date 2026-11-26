## Current issues

- Symexec succeeded once from `QualifiedCProgramming/` and generated fresh `p104_unique_digits_goal.v`, `p104_unique_digits_proof_auto.v`, and `p104_unique_digits_proof_manual.v`.
- `deps/p104_unique_digits.v`, `p104_unique_digits_goal.v`, and `p104_unique_digits_proof_auto.v` compile successfully with the runner load-path.
- Manual proof is still incomplete.
- Current failing point:
  - File: `SeparationLogic/examples/CAV/proof_20260625_00532612389_p104_unique_digits/p104_unique_digits_proof_manual.v`
  - Witness: `proof_of_p104_unique_digits_entail_wit_4_1`
  - Symptom: `split_pure_spatial` spatial branch is not fully discharged by a plain `cancel`; the remaining goal is the reordered spatial entailment
    `IntArray.seg ... ** IntArray.full ... ** fields |-- IntArray.full ... ** fields ** IntArray.seg ...`
  - This is a proof-script issue, not a confirmed contract/program mismatch.

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `proof_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260625_00532612389_p104_unique_digits/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260625_00532612389_p104_unique_digits/logs/agent_last_message_20260625_005326.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
