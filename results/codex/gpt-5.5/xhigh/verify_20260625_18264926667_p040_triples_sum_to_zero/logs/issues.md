# Issues

## Resolved

- `qcp-mcp` was unavailable in subagent sessions, so annotation rounds used scratch symexec fallback under the active Coq `.tmp` directory. Formal symexec was run only by main on the active QCP mirror.
- Initial annotation used initialized `store_int(&j, j0)` / `store_int(&k, k0)` in the outer invariant before those locals were assigned. `vc-proving` showed `entail_wit_1` was unprovable from `|->_`. The annotation was corrected to preserve `has_permission(&j)` / `has_permission(&k)`, then symexec was refreshed.
- `return_wit_1` required an ordered-scan completeness argument. It was proved locally inside the witness proof without adding top-level helper lemmas or changing the read-only deps spec.
- One final `goal_check` run failed due to a mistyped load-path command. The exact prescribed command was rerun and passed.

## Final Checks

- Symexec reached the end of `p040_triples_sum_to_zero`.
- Ordered `coqc` passed for deps, goal, proof_auto, proof_manual, and goal_check.
- Formal `proof_manual.v` contains no `Admitted`, no `Axiom`, and only the ten expected witness lemmas.
- No `common_case_formal_lib` exists for this case; staged deps were not edited.
