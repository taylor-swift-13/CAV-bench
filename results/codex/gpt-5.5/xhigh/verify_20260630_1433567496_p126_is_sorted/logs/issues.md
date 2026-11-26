# Issues

- `qcp-mcp` was unavailable in the current tool context for the annotation subagent. The annotation was checked semantically against the official annotation-checking criteria, then validated by formal `symexec` on the active QCP mirror.
- Initial C file had no loop invariant. Added a predicate-first invariant using `sorted_no_triple_prefix(i, lv)` plus stable pre-state bridges and preserved `IntArray::full`.
- Generated `p126_is_sorted_proof_manual.v` contained seven admitted manual entailment witnesses. VC checking classified all as provable; VC proving produced helper-free proofs for all seven witnesses.
- During final compile, one `goal_check` attempt used a mistyped load path `listLib`; rerunning with the prompt's required `-R listlib ListLib` succeeded.

Resolved checks:

- Symexec reached the end of `p126_is_sorted`.
- Dependency, goal, proof_auto, proof_manual, and goal_check all compile in order.
- Formal manual has no `Admitted`, no extra `Axiom`, and no helper definitions.
- No contract/program mismatch was found.
