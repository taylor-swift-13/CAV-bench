## Issues

- Initial state: the active case had no generated `p135_can_arrange_{goal,proof_auto,proof_manual,goal_check}.v` files yet, so the first step was to add loop annotation and run symexec.
- Annotation fix: added a loop invariant in `verify_20260618_2016337893_p135_can_arrange.c` using the existing predicate `can_arrange_prefix` from `deps/p135_can_arrange.v`. This was enough for symexec to reach end-of-file.
- Proof fix: `p135_can_arrange_proof_manual.v` contained four `Admitted` goals. They were discharged by splitting spatial/pure parts, cancelling `IntArray::full`, and unfolding `can_arrange_prefix` / `problem_135_spec`.
- Compile hiccup: the first proof attempt treated witness goals as plain `Prop`, but they are separation-logic entailments. Reworked the proofs to use `split_pure_spatial` and `dump_pre_spatial`.
- References consulted: `QCP_examples/QCP_demos_LLM/sum.c`, `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`, and the required QCP skill/docs from the prompt.

Final Result: Success
