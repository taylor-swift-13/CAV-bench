## Issues

- Initial `symexec` failed with `Lack of assertions in some paths for the loop` at the outer and inner `for` loops.
  Fix: added predicate-first outer/inner loop invariants based on `scanned_i` and `scanned_j`.

- Inner-loop setup then failed with `cannot find the program variable j in assertion`.
  Fix: preserved the live local `j` resource in the outer invariant with `has_permission(&j)`.

- Generated VC/proof stage required manual witness coverage for:
  - `safety_wit_4`
  - `entail_wit_1` through `entail_wit_4`
  - `return_wit_1`
  - `return_wit_2`
  Fix: proved all of them in `p043_pairs_sum_to_zero_proof_manual.v` without adding helper lemmas or forbidden top-level definitions.

- `goal_check.v` initially failed because `proof_of_p043_pairs_sum_to_zero_safety_wit_4` was missing from both `proof_auto` and `proof_manual`.
  Fix: added `proof_of_p043_pairs_sum_to_zero_safety_wit_4` to `p043_pairs_sum_to_zero_proof_manual.v`.

## References Read

- `../skills/verify/SKILL.md`
- `.agents/skills/{verification-orchestrator,annotation-filling,annotation-checking,vc-checking,vc-proving,final-check}/SKILL.md`
- `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
- `.agents/skills/annotation-filling/docs/{annotation-rules,predicate-first-annotation,common-annotation-errors}.md`
- `.agents/skills/vc-proving/docs/{use-notes,separation-logic-whole-proof-tactics,refinement-proof-tactics,reference-cases}.md`
- `.agents/skills/final-check/docs/{use-notes,symexec-refresh,coq-compilation,admitted-review-and-cleanup}.md`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/{sortArray.c,sortArray2.c}`
- `SeparationLogic/examples/QCP_demos_LLM/{majorityElement_proof_manual.v,sum_proof_manual.v}`
- `tutorial/{T3-assertion-and-invariant.md,T4-symbolic-execution.md}`

## Outcome

- `run_audit.sh` returned `0`.
- `p043_pairs_sum_to_zero_proof_manual.v` has no `Admitted` / `admit` / `Abort` / extra `Axiom`.

Final Result: Success
