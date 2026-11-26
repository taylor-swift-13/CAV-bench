# Issues

## QCP parser compatibility

- Initial symexec failed on angle-bracket system includes at line 1. The active QCP mirror uses the local verification headers only.
- After removing system includes, QCP reported unsupported or unavailable C-library surface syntax: `size_t`, `NULL`, and undeclared `malloc`.
- Mirror-only compatibility edits:
  - removed system includes rejected by QCP parser;
  - removed `const` from the pointer parameter;
  - replaced `(size_t)numbers_size` with `numbers_size`;
  - replaced `NULL` with `0`;
  - added a local QCP-compatible `malloc` declaration.

## Verification outcome

- Canonical symexec reached the end of `p021_rescale_to_unit`.
- Generated `p021_rescale_to_unit_proof_manual.v` is empty, so there are no manual witness obligations.
- Dependency-ordered Coq compilation passed for the staged dependency, goal, proof_auto, proof_manual, and goal_check files.
- Structural scans found no `Admitted.`, `Axiom`, `Abort.`, or forbidden lemma usage.

Final Result: Success
