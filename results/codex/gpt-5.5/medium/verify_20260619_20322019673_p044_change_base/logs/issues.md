# Issues

## Resolved

- Initial active Coq target files were absent. Ran symexec in the QCP mirror after annotation repair to generate `p044_change_base_goal.v`, `p044_change_base_proof_auto.v`, `p044_change_base_proof_manual.v`, and `p044_change_base_goal_check.v`.
- `qcp-mcp` was not exposed to the annotation subagent. The annotation round used scratch symexec validation instead; scratch symexec reached the end of `p044_change_base`.
- Generated `p044_change_base_proof_manual.v` contained 12 admitted manual witnesses. The first vc-proving round completed 9 witnesses and blocked on `p044_change_base_entail_wit_9`, specifically the local mathematical fact that `base_digits` satisfies `problem_44_spec`. A second focused vc-proving round completed that proof with a local functional induction inside the witness proof.

## Final Checks

- Final symexec completed successfully after proof integration.
- Dependency-ordered `coqc` completed for `deps/string_bridge.v`, `deps/p044_change_base.v`, `p044_change_base_goal.v`, `p044_change_base_proof_auto.v`, `p044_change_base_proof_manual.v`, and `p044_change_base_goal_check.v`.
- Manual proof audit found no `Admitted.`, no extra `Axiom`, and no forbidden top-level definitions in `p044_change_base_proof_manual.v`.
- `p044_change_base_proof_manual.v` contains only `proof_of_p044_change_base_*` witness lemmas.
