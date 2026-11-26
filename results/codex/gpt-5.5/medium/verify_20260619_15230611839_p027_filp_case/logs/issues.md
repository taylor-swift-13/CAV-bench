# Issues

Result: Success.

- Initial staged C file had no loop invariant for the output buffer construction, so symexec could not establish the generated obligations directly.
- The first annotation draft used `@pre` on logical variables in assertions; symexec rejected those expressions. The annotation was corrected to use current logical variables and `str == str@pre` only for the C pointer.
- A full spatial final assertion after writing the terminator made QCP generate unprovable cleanup/local-store obligations. The final post-loop annotation was narrowed to pure facts plus `problem_27_spec(l, out_l)`, while preserving the spatial resources through the C statement itself.
- `goal_check.v` initially failed because the manual witness lemmas in `p027_filp_case_proof_manual.v` were missing. The manual proof file now contains proofs for all generated witness lemmas and no helper definitions.
- The interactive qcp-mcp path was unavailable in this environment, so annotation work was checked through isolated subagent review, repeated symexec, VC triage, and the required final Coq compile sequence.

Resolved artifacts:

- Annotated C: `QCP_examples/CAV/verify_20260619_15230611839_p027_filp_case/verify_20260619_15230611839_p027_filp_case.c`
- Manual proof: `SeparationLogic/examples/CAV/verify_20260619_15230611839_p027_filp_case/p027_filp_case_proof_manual.v`
- Generated QCP files refreshed by symexec: `p027_filp_case_goal.v`, `p027_filp_case_proof_auto.v`, `p027_filp_case_goal_check.v`

Final Result: Success
