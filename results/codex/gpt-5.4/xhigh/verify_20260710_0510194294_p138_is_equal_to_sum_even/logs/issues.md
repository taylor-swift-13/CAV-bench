## Issues

- Issue 1: `p138_is_equal_to_sum_even_proof_manual.v` was generated with 3 unresolved manual witnesses:
  - `proof_of_p138_is_equal_to_sum_even_return_wit_1`
  - `proof_of_p138_is_equal_to_sum_even_return_wit_2`
  - `proof_of_p138_is_equal_to_sum_even_return_wit_3`
  Resolution:
  - Ran `vc-checking` on the frozen goal. All three witnesses were `proofable` with no annotation rework and no helper lemma needs.
  - Proved all three witnesses by unfolding `problem_138_spec`, splitting the iff, and discharging the branch facts with direct pure reasoning.
  - For the even branches, used a local bridge `Z.rem_mod_eq_0` to convert `%` facts from the VC into `mod` facts used by `problem_138_spec`.

- Issue 2: final-check cleanup had transient scratch and `.aux` artifacts after proving/compilation.
  Resolution:
  - Deleted case-local proving scratch under `SeparationLogic/examples/CAV/verify_20260710_0510194294_p138_is_equal_to_sum_even/.tmp`.
  - Deleted case-local `.aux` files under the active Coq case directory.
  - Left runner-managed `logs/.tmp` untouched because it is not case proof output created by this round.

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
- `.agents/skills/vc-proving/docs/refinement-proof-tactics.md`
- `.agents/skills/vc-proving/docs/reference-cases.md`
- `.agents/skills/final-check/docs/use-notes.md`
- `.agents/skills/final-check/docs/symexec-refresh.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `.agents/skills/final-check/docs/admitted-review-and-cleanup.md`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

Final Result: Success
