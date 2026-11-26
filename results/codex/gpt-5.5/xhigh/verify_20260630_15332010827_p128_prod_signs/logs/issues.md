# Issues

Case: `p128_prod_signs`

## Encountered

- Initial active Coq target files were absent; formal symexec generated `p128_prod_signs_goal.v`, `p128_prod_signs_proof_auto.v`, `p128_prod_signs_proof_manual.v`, and `p128_prod_signs_goal_check.v`.
- `annotation-subagent` had no exposed `qcp-mcp` session, so it used scratch-only `linux-binary/symexec` under the active case `.tmp/annotation` and returned a passed annotation-checking report.
- Manual proof obligations were generated in `p128_prod_signs_proof_manual.v`: 10 witness lemmas initially contained `Admitted`.
- `vc-proving` worker pipeline scripts were unavailable by runner read boundary, so `vc-proving-subagent` retained phase ownership and used serial scratch fallback with `coqc` feedback.

## Resolution

- Added predicate-first loop annotations using the existing mathematical predicates from `deps/p128_prod_signs.v`, especially `prod_signs_prefix`.
- Proved all 10 formal manual witness lemmas in `p128_prod_signs_proof_manual.v` without adding helper lemmas, top-level definitions, `Axiom`, or `Admitted`.
- Final symexec reached the end of `abs` and `p128_prod_signs`; it reported the existing manual proof file was not overwritten, which is expected after manual integration.
- Final ordered QCP compile passed for the staged dep, generated goal, generated proof_auto, proof_manual, and goal_check.

Final Result: Success
