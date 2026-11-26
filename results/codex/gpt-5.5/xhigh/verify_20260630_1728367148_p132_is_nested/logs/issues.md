# Issues

## Resolved

- Initial symexec failed at `verify_20260630_1728367148_p132_is_nested.c:55:4` with `Lack of assertions in some paths for the loop`.
  - Cause: the `for` loop had no invariant.
  - Fix: added a loop `Inv Assert` tying `state` to `subseq_state_prefix(i, l)`, preserving bounds, preconditions, nonzero string facts, and `CharArray::full`.

- After the first successful symexec, `p132_is_nested_proof_manual.v` was still empty because QCP would not overwrite an existing manual file.
  - Fix: preserved the stale empty manual under the active Coq `.tmp` directory, regenerated the current manual skeleton, and proved all 12 manual witness lemmas.

## Environment Notes

- `qcp-mcp` and `rocq-mcp` were not exposed in this runner session.
- Annotation and proof phases used the required subagent structure, with scratch-only work and command-based `symexec` / `coqc` gates.
- No `contract_program_mismatch_blocker` was found.

## Final Check

- Symexec reached the end of `p132_is_nested`.
- Dependency-ordered Coq compilation passed through `p132_is_nested_goal_check.v`.
- `p132_is_nested_proof_manual.v` has no manual proof holes, no extra assumptions, no debug commands, and no helper declarations outside the 12 witness lemmas.

Final Result: Success
