# Issues

## Resolved

- `qcp-mcp` was not available to the annotation subagent. The annotation round used scratch symexec plus manual annotation-checking against the QCP spec-quality rules. Main then integrated only the checked loop invariant/assertion and ran the official symexec command successfully.
- The annotation subagent reported one experimental scratch command had temporarily truncated the official C file, then restored it. Main independently diffed the official C against the scratch candidate before integration; the only accepted official C change was the loop invariant and post-loop assertion.
- Six manual obligations were generated: `p085_add_safety_wit_14`, `p085_add_entail_wit_1`, `p085_add_entail_wit_2`, `p085_add_entail_wit_3_1`, `p085_add_entail_wit_3_2`, and `p085_add_return_wit_1`. They were proven in scratch by `vc-proving-subagent`, then integrated into the official manual proof.

## References Used

- QCP official skills/docs requested in the prompt.
- `QCP_examples/QCP_demos_LLM/sum.c`
- `SeparationLogic/examples/QCP_demos_LLM/sum_goal.v`
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v`

## Final Status

- Symexec succeeded on the active annotated C.
- Dependency-ordered Coq compilation succeeded for deps, goal, proof_auto, proof_manual, and goal_check.
- Manual proof review found no `Admitted`, no extra `Axiom`, and no top-level helper definitions in `p085_add_proof_manual.v`.
