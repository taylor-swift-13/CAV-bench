# Issues

## Annotation Resource Preservation

- Symptom: initial formal symexec failed at the assertion after the inner loop with `cannot find the program variable j(340) in assertion`.
- Cause: `j` is declared at function scope, but the full assertion after the inner loop dropped the live local variable resource.
- Fix: preserved `j` across the outer loop with `has_permission(&j)` and added `j == l_size` at the inner-loop exit assertion.

## Stale Empty Manual Skeleton

- Symptom: `p043_pairs_sum_to_zero_goal_check.v` initially failed because `proof_of_p043_pairs_sum_to_zero_entail_wit_1` was missing.
- Cause: the first failed symexec had left an empty `p043_pairs_sum_to_zero_proof_manual.v`; a later successful symexec preserved it.
- Fix: preserved the stale empty file under case `.tmp`, reran symexec, regenerated the manual skeleton, and proved all seven manual witness lemmas.

## References Used

- Repo verify skill: `../skills/verify/SKILL.md`
- QCP skills/docs: listed official workflow skills plus annotation, VC, and final-check docs from `.agents/skills/`
- Style examples: `QCP_examples/QCP_demos_LLM/sum.c`, `QCP_examples/QCP_demos_LLM/majorityElement.c`
- Proof examples: `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`, `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v`

Final Result: Success
