# Issues

Case: `p101_words_string`

## Encountered

1. Initial formal symexec failed at the outer scan loop:
   - Command: runner-provided `linux-binary/symexec`.
   - Failure: `Lack of assertions in some paths for the loop!`
   - Location: `verify_20260708_06012020963_p101_words_string.c:85:4`.
   - Resolution: added annotation-only assertions and invariants for the outer scan loop, the two word-copy loops, branch re-entry states, and final return state. Executable C statements and the function contract were preserved.

2. The first generated manual file was empty because a zero-byte manual file already existed:
   - Symexec warning: `manual proof file not updated. file open failed or file already exists`.
   - Resulting failure: `goal_check.v` reported missing `proof_of_words_string_entail_wit_1`.
   - Resolution: backed up generated files under the active Coq `.tmp`, removed only the empty manual file, reran symexec, and regenerated the manual skeleton.

3. Manual VC obligations were generated:
   - Scope: `proof_of_words_string_entail_wit_1` through `proof_of_words_string_entail_wit_17_3`, plus `return_wit_1` and `return_wit_2`.
   - Resolution: completed all manual proofs in `p101_words_string_proof_manual.v`.

4. QCP-MCP was unavailable in this environment:
   - Annotation subagent reported no QCP-MCP executable/tool interface.
   - Resolution: used direct scratch symexec under the active Coq `.tmp` for annotation feedback, then main ran formal symexec with the exact runner command.

5. Read-only staged dependency caveat:
   - `deps/p101_words_string.v` contains the forbidden lemma name `derivable1_sepcon_comm` at line 202 inside the staged dependency proof text.
   - This dependency is runner-provided and read-only for this task, so it was not edited.
   - The formal manual proof was scanned separately and contains no forbidden lemma names.

## Final Status

- Formal symexec reached the end of `words_string`.
- Dependency, goal, proof auto, proof manual, and goal check compiled in dependency order.
- `p101_words_string_proof_manual.v` has no `Admitted.`, no top-level `Axiom`, and no forbidden lemma names.
- All generated `.aux`, `.vo`, `.glob`, `.vok`, `.vos`, and active case `.tmp` proof/annotation scratch files were removed.
- Environment-owned runtime directories under `logs/.tmp` could not be deleted because `.agents` / `.codex` mounts were busy; no verification probe or proof files were placed there by this run.

Final Result: Success
