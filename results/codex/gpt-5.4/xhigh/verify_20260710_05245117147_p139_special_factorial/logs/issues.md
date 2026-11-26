## Issues

- issue: active case Coq directory initially had no generated target files (`p139_special_factorial_goal.v`, `p139_special_factorial_proof_auto.v`, `p139_special_factorial_proof_manual.v`, `p139_special_factorial_goal_check.v` were absent).
  resolution: added a loop invariant to the active annotated C and ran the provided `linux-binary/symexec` command to generate the case artifacts.

- issue: manual obligations remained in `p139_special_factorial_proof_manual.v` after symexec.
  obligations:
  - `proof_of_p139_special_factorial_safety_wit_4`
  - `proof_of_p139_special_factorial_safety_wit_5`
  - `proof_of_p139_special_factorial_entail_wit_1`
  - `proof_of_p139_special_factorial_entail_wit_2`
  - `proof_of_p139_special_factorial_return_wit_1`
  resolution: discharged them with real proofs using `pre_process`, `split_pure_spatial` / `split_pures`, arithmetic reasoning, and bounded case analysis on `i` with `vm_compute` for the finite range `1 <= i <= 8`.

- issue: compile generated `.aux` files in the active case Coq directory.
  resolution: deleted the current case `.aux` files after successful final compilation.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/verification-orchestrator/SKILL.md`
- `.agents/skills/verification-orchestrator/docs/use-notes.md`
- `.agents/skills/verification-orchestrator/docs/phase-ownership.md`
- `.agents/skills/verification-orchestrator/docs/state-machine.md`
- `.agents/skills/verification-orchestrator/docs/artifact-templates.md`
- `.agents/skills/verification-orchestrator/docs/delegation-contracts.md`
- `.agents/skills/verification-orchestrator/docs/invalidation-rules.md`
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
- `.agents/skills/final-check/docs/use-notes.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/simple_arith/add.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
- `tutorial/T3-assertion-and-invariant.md`
- `tutorial/T4-symbolic-execution.md`

## Final Audit Notes

- `p139_special_factorial_proof_manual.v` contains only witness lemmas for this case.
- No `Admitted.` remains in `p139_special_factorial_proof_manual.v`.
- No extra `Axiom` was introduced in `p139_special_factorial_proof_manual.v`.
- No case-local `common_case_formal_lib` was needed for this case.

Final Result: Success
