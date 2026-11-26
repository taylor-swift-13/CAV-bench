# Issues Log

## 2026-07-19

- Case: `verify_20260720_023812515_p126_is_sorted`
- Target: `p126_is_sorted`
- Paths:
  - Annotated C: `QCP_examples/CAV/verify_20260720_023812515_p126_is_sorted/verify_20260720_023812515_p126_is_sorted.c`
  - Coq mirror: `SeparationLogic/examples/CAV/verify_20260720_023812515_p126_is_sorted`

### Issue 1: missing loop invariant on first symexec pass

- Failure gate: `linux-binary/symexec`
- Error: `Lack of assertions in some paths for the loop!`
- Location: `verify_20260720_023812515_p126_is_sorted.c:39:4`
- Resolution: added a loop `Inv Assert` tracking:
  - `lst_size` bounds
  - `lst_size == Zlength(lv)`
  - `problem_126_pre(lv)`
  - `sorted_no_triple_prefix(i, lv)`
  - unchanged array resource

### Issue 2: proof bundle needs manual witness proofs

- After symexec, `goal.v`, `proof_auto.v`, and `goal_check.v` were generated successfully.
- `p126_is_sorted_proof_manual.v` had to supply manual witness proofs.
- Successfully proved:
  - `proof_of_p126_is_sorted_entail_wit_1`
  - `proof_of_p126_is_sorted_entail_wit_2_1`
  - `proof_of_p126_is_sorted_entail_wit_2_2`
- `goal_check` then reported the next missing field:
  - `proof_of_p126_is_sorted_entail_wit_2_3`

### Issue 3: witness `proof_of_p126_is_sorted_entail_wit_2_3` appears semantically blocked

- Failure gate: `coqc examples/CAV/verify_20260720_023812515_p126_is_sorted/p126_is_sorted_goal_check.v`
- Error:
  - `The field proof_of_p126_is_sorted_entail_wit_2_3 is missing`
- Relevant generated theorem shape:
  - Premises include
    - `Znth i lv 0 = Znth (i - 2) lv 0`
    - `Znth i lv 0 = Znth (i - 1) lv 0`
    - `i >= 2`
    - `i < lst_size_pre`
    - `sorted_no_triple_prefix i lv`
  - Conclusion requires `sorted_no_triple_prefix (i + 1) lv`
- Why this is blocked:
  - The conclusion is false for reachable inputs such as a length-3 list with three equal adjacent values at the checked index.
  - I was not able to make this witness provable without changing the generated VC shape.

### Annotation experiment that was reverted

- I temporarily added branch-local asserts on the early `return 0` paths to try to redirect the VC shape toward the return branch.
- That changed symexec behavior to a new failure:
  - `Cannot derive the precondition of Memory Read`
  - Location: `verify_20260720_023812515_p126_is_sorted.c:52:8`
- I reverted those branch-local asserts and restored the last stable annotation-only version.

### Current status

- Stable artifacts exist for:
  - `p126_is_sorted_goal.v`
  - `p126_is_sorted_proof_auto.v`
  - `p126_is_sorted_proof_manual.v`
  - `p126_is_sorted_goal_check.v`
- Remaining blocker: `proof_of_p126_is_sorted_entail_wit_2_3`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `leakage_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_023812515_p126_is_sorted/logs/leakage_audit.json;verify_audit_success:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_023812515_p126_is_sorted/logs/verify_audit.json;audit_check_coqc_failed:/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_023812515_p126_is_sorted/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/main/CAV-bench/output/verify_20260720_023812515_p126_is_sorted/logs/agent_last_message_20260720_023812.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
