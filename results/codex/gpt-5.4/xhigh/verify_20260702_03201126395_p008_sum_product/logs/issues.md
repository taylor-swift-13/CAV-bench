# Issues

- Issue: the staged C file had no loop invariant for the `for` loop, so symexec could not justify the prefix semantics needed for the sum/product loop.
  Resolution: added a complete `Inv Assert` tracking `sum == prefix_sum(lv, i)`, `product == prefix_product(lv, i)`, loop bounds, unchanged source array ownership, and the allocated output buffer ownership.

- Issue: after writing `out[0]` and `out[1]`, the return path still exposed two raw stores instead of `IntArray::full(out, 2, ...)`, which would have left an extra manual entailment burden at return.
  Resolution: added a final `Assert` before `return` that re-establishes `IntArray::full(out, 2, cons(sum, cons(product, nil)))`. This changed the generated VC shape and introduced `p008_sum_product_entail_wit_3`, which was then proved manually.

- Issue: the second symexec run preserved the existing `p008_sum_product_proof_manual.v` and emitted `Warning: manual proof file not updated. file open failed or file already exists.`
  Resolution: preserved the pre-rerun generated `.v` files under the case Coq `.tmp/` directory before rerunning symexec, then reused the existing manual proof structure and extended it for the new witness.

- Issue: one exploratory compile attempt failed because `proof_auto.v` was launched before `goal.v` had finished compiling.
  Resolution: reran the final compile strictly in dependency order: `deps -> goal -> proof_auto -> proof_manual -> goal_check`.

- Workflow note: two `annotation-subagent` spawn attempts timed out without returning a report.
  Resolution: treated the subagent sessions as unrecoverable tool failures, recorded the fallback, and completed the annotation/proof loop on the main thread so the case could still reach a checked end state.

- Reference files actually consulted during the fix:
  - `QCP_examples/QCP_demos_LLM/sum.c`
  - `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/int_array_strategy_proof.v`
  - `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  - `.agents/skills/annotation-filling/docs/annotation-rules.md`
  - `.agents/skills/annotation-filling/docs/predicate-first-annotation.md`
  - `.agents/skills/annotation-filling/docs/common-annotation-errors.md`
  - `.agents/skills/annotation-filling/docs/builtin-array-string-support.md`
  - `.agents/skills/annotation-checking/docs/spec-quality-checklist.md`
  - `.agents/skills/vc-proving/docs/separation-logic-whole-proof-tactics.md`

Final Result: Success
