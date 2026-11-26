# Issues

Case: `p142_sum_squares`

References used:
- `QCP_examples/QCP_demos_LLM/sum.c`
- `QCP_examples/QCP_demos_LLM/array_cases.c`
- `QCP_examples/QCP_demos_LLM/majorityElement.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

## Resolved

- Initial active C had no loop invariant, so symexec could not be expected to generate provable VCs. Added a predicate-first loop invariant maintaining `sum == transformed_prefix_sum(i, input_l)`, input/pre-state bridges, range facts, index bounds, and `IntArray::full`.
- `qcp-mcp` was unavailable to the annotation subagent, so annotation checking was performed semantically on scratch and then validated by formal symexec in the QCP mirror.
- Generated `proof_manual.v` contained 11 admitted manual witnesses. They were discharged with real Rocq proofs in the formal manual file. No top-level helper lemmas, new definitions, or axioms were added.

## Final Check

- Symexec: passed to file end.
- `coqc` dependency order: deps, goal, proof_auto, proof_manual, goal_check all passed.
- Manual proof audit: no `Admitted.` or extra `Axiom`.
- Manual structure audit: only expected witness lemma declarations.

Final Result: Success
