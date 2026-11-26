## Issues

1. `symexec` initially failed at `verify_20260720_190705v_p154_cycpattern_check.c:86` with `Lack of assertions in some paths for the loop!`.
Resolution: added a loop invariant for the `shift` loop in `p154_cycpattern_check`, preserving string resources, length facts, nonzero-character facts, and a witness-based summary for whether an earlier rotation has been found.

2. Several stronger invariant drafts were rejected by QCP with `Expected proposition`.
Resolution: kept the invariant in the accepted fragment by using a top-level existential witness plus first-order facts, instead of nested proposition shapes that QCP would not parse.

3. `goal_check` initially failed because `proof_of_p154_cycpattern_check_return_wit_1` / related return witnesses were missing.
Resolution: recompiled the regenerated `goal.v`, then completed the three manual return-witness lemmas in `p154_cycpattern_check_proof_manual.v`.

## References Used

- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `QCP_examples/QCP_demos_LLM/chars.c`
- `SeparationLogic/examples/LLM_bench/Engineering/string/strlen_proof_manual.v`
- `SeparationLogic/examples/LLM_bench/Engineering/string/search_proof_manual.v`
- `.agents/skills/annotation-filling/docs/annotation-rules.md`
- `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
- `.agents/skills/annotation-filling/docs/common-annotation-errors.md`

Final Result: Success
