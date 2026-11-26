## Current Issues

- `symexec` is now successful after adding loop invariants, branch-local range asserts, and call-shape asserts in `verify_20260618_00351527898_p070_strange_sort_list.c`.
- The current blocking point is manual Rocq proof completion in `p070_strange_sort_list_proof_manual.v`.
- `goal_check.v` currently fails because `proof_manual.v` is still missing required manual witness fields such as `proof_of_p070_strange_sort_list_entail_wit_1`.
- During proof work, one concrete mismatch was identified:
  - `p070_strange_sort_list_entail_wit_2` after `pre_process` does not expose the same left-hand shape I initially assumed.
  - After `Exists ...` and `prop_apply IntArray.full_Zlength`, the left state contains `IntArray.full sorted (i + 1) (...)`, not the `seg + undef_seg` split that the first proof draft expected.
  - This means the current `proof_manual.v` skeleton needs to be reworked witness-by-witness against the actual `pre_process` state.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/annotation-filling/SKILL.md`
- `.agents/skills/annotation-checking/SKILL.md`
- `.agents/skills/vc-checking/SKILL.md`
- `.agents/skills/vc-proving/SKILL.md`
- `.agents/skills/final-check/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
- `.agents/skills/vc-proving/docs/use-notes.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/vc-proving/docs/refinement-vc-tutorial/safeExec_proof_tutorial.md`
- `.agents/skills/vc-proving/docs/refinement-vc-tutorial/refinement_proof_tutorial.md`
- `.agents/skills/vc-proving/docs/refinement-vc-tutorial/spatial_proof_tutorial.md`
- `.agents/skills/final-check/docs/use-notes.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/sortArray.c`
- `QCP_examples/QCP_demos_LLM/sortArray2.c`
- `QCP_examples/QCP_demos_LLM/sortArray3.c`
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

## Agent Protocol Violation

- Reason: `agent_exited_before_success_or_legal_fail`
- Audit detail: `audit_check_coqc_failed:/home/yangfp/CAV/C/CAV/output/verify_20260618_00351527898_p070_strange_sort_list/logs/audit_check_coqc.log`
- Final result detail: `metrics_missing_final_result`
- Last message: `/home/yangfp/CAV/C/CAV/output/verify_20260618_00351527898_p070_strange_sort_list/logs/agent_last_message_20260618_003515.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
