# Issues

Case: `p134_check_if_last_char_is_a_letter`

## Resolved

- Annotation needed a post-alpha hidden fact before `chr` was overwritten. Added an `Assert` carrying `is_alpha(Znth(len - 1, l, 0))`, length facts, nonzero character facts, and the preserved `CharArray::full` resource.
- VC checking then exposed a missing `@pre` bridge: three return witnesses had `CharArray::full txt ...` in the precondition while the postcondition expected `CharArray::full txt_pre ...`. Added `txt == txt@pre` to the same assertion and reran symexec.
- One `goal_check.v` compile attempt failed due to stale `.vo` ordering after a previous compile of generated files. Recompiled `goal -> proof_auto -> proof_manual -> goal_check` sequentially; the inconsistency cleared.

## References Used

- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
- `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`
- `.agents/skills/final-check/docs/coq-compilation.md`
- `QCP_examples/QCP_demos_LLM/kmp_rel.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/QCP_demos_LLM/char_array_strategy_proof.v`

## Final Status

Symexec reached the end. All nine manual witnesses are proved. The final dependency-ordered `coqc` sequence passed through `goal_check.v`. No `Admitted` or extra `Axiom` remains in `p134_check_if_last_char_is_a_letter_proof_manual.v`.

Final Result: Success
