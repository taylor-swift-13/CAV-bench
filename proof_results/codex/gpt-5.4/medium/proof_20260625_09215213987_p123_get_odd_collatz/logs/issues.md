## issues

- gate: contract_program_mismatch_blocker
- case: p123_get_odd_collatz
- function: p123_get_odd_collatz
- mode: run-proof
- symptom:
  - `symexec` succeeded exactly once.
  - `deps -> goal -> proof_auto -> proof_manual -> goal_check` all compile if `p123_get_odd_collatz_proof_manual.v` keeps the generated `Admitted`.
  - final-check fails on manual-proof review because all 7 manual obligations remain unproved.
- key blocker:
  - The critical obligation is `p123_get_odd_collatz_entail_wit_7` in `p123_get_odd_collatz_goal.v`.
  - Its postcondition requires `problem_123_spec n_pre sorted_l`.
  - The available staged facts only give:
    - `odd_collatz_prefix n_pre 1 output_l_2`
    - `Permutation output_l_2 sorted_l_2`
    - `sorted_int_list_by 1 sorted_l_2`
    - `problem_123_pre n_pre`
  - In `deps/p123_get_odd_collatz.v`, `problem_123_pre` only provides safety bounds through `collatz_step_safe`; it does not relate `odd_collatz_prefix` to `collatz_list` / `problem_123_spec`.
  - There is no staged lemma or annotation fact bridging `odd_collatz_prefix n_pre 1 ...` to `problem_123_spec n_pre ...`.
- why this is a contract/program mismatch blocker:
  - The staged C proof contract asks the manual proof to establish the full external spec `problem_123_spec`.
  - The staged invariant/assertion vocabulary only preserves `odd_collatz_prefix`, which is strictly weaker than the external spec and lacks a provided refinement lemma.
  - Because the user explicitly prohibited editing the annotated C, contracts, invariants, assertions, generated goal/auto/check files, and `deps/`, this missing bridge cannot be repaired inside the allowed proof-only write set.
- relevant paths:
  - `QCP_examples/CAV/proof_20260625_09215213987_p123_get_odd_collatz/proof_20260625_09215213987_p123_get_odd_collatz.c`
  - `SeparationLogic/examples/CAV/proof_20260625_09215213987_p123_get_odd_collatz/p123_get_odd_collatz_goal.v`
  - `SeparationLogic/examples/CAV/proof_20260625_09215213987_p123_get_odd_collatz/p123_get_odd_collatz_proof_manual.v`
  - `SeparationLogic/examples/CAV/proof_20260625_09215213987_p123_get_odd_collatz/deps/p123_get_odd_collatz.v`
- references read:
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
  - `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
  - `.agents/skills/vc-proving/docs/reference-cases.md`
  - `.agents/skills/final-check/docs/use-notes.md`
  - `.agents/skills/final-check/docs/coq-compilation.md`
  - `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
  - `.agents/skills/final-check/docs/symexec-refresh.md`

Final Result: Fail

## Agent Protocol Violation

- Reason: `proof_audit_failed`
- Audit detail: `verify_audit_failed:/home/yangfp/CAV/C/CAV/output/proof_20260625_09215213987_p123_get_odd_collatz/logs/verify_audit.json:categories=forbidden_import,proof_stub`
- Final result detail: `metrics_contains_final_result_fail`
- Last message: `/home/yangfp/CAV/C/CAV/output/proof_20260625_09215213987_p123_get_odd_collatz/logs/agent_last_message_20260625_092152.txt`
- Expected behavior: keep proving/editing until QCP final-check succeeds, external timeout stops the run, or a contract-program mismatch blocker requires Contract/user decision.
