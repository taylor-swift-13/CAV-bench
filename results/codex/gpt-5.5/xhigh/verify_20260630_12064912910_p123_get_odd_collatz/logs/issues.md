# Issues

- Initial active Coq directory had no generated target `.v` files. Added predicate-first annotations for the Collatz collection loop and sort bridge, then ran symexec successfully.
- `annotation-subagent` first reported a possible postcondition/current-`n` mismatch. Main checked generated QCP examples and confirmed `Ensure` parameters compile as `_pre` values, then the annotation round completed with no `annotation_scratch_lib` changes.
- `vc-proving-subagent` initially blocked on `p123_get_odd_collatz_entail_wit_4`; the missing proof was a local mathematical bridge from `odd_collatz_prefix n_pre 1 collected_l` to `problem_123_spec n_pre output_l`.
- Re-entry proving fixed the bridge with a local path/fuel induction inside the witness proof. No top-level helper lemma, `Axiom`, or `Admitted` was added.

Reference examples/docs used: `QCP_examples/QCP_demos_LLM/array_cases.c`, `sortArray3.c`, `sum.c`, `majorityElement.c`, `simple_arith/Always_pos.c`, `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`, and the required QCP skill docs.

Final checks: symexec succeeded; `deps/p123_get_odd_collatz.v`, goal, proof_auto, proof_manual, and goal_check all compiled in dependency order.

Final Result: Success
