# Issues

## Annotation

- Initial symexec failed while parsing the loop invariant because `@pre` was applied to logical `With` variables (`l@pre`, `len@pre`). QCP only accepts `@pre` on program variables. Removed those bridges and kept program-variable bridge `brackets == brackets@pre`.
- After that change, symexec reached the end of `p061_correct_bracketing` and regenerated the target Coq files.

## Proof

- `goal_check` initially failed because 11 witnesses were absent from both generated auto proof and manual proof, starting with `proof_of_p061_correct_bracketing_safety_wit_4`.
- Added real manual proofs for the 11 missing witnesses in `p061_correct_bracketing_proof_manual.v`.
- No contract/program mismatch was found.

## Cleanup

- Removed generated `.aux` files and case scratch proof/annotation artifacts.
- `logs/.tmp` still contains Codex sandbox mount placeholders (`.agents`, `.codex`, `codex-bwrap-synthetic-mount-targets-1000`) that the OS reports as busy during this live agent session. They contain no case proof or annotation artifact and should be released when the session exits.

Final Result: Success
