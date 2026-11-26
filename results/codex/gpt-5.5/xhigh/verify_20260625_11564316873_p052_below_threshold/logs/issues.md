# Issues

## Resolved

- Missing loop invariant in the staged C caused the initial contract to be insufficient for symexec/proof. Added a predicate-first invariant recording the processed-prefix property: every element before `i` is below `t`.
- `qcp-mcp` was not exposed in this session. The annotation subagent used scratch-only symexec for validation and did not overwrite formal generated files.
- The runner boundary forbids reading/running repo scripts, so vc-proving used a serial scratch fallback instead of the default worker script pipeline.
- Final symexec reported `manual proof file not updated` because the proof manual already existed. The manual proof was preserved and later compiled successfully.
- A vc-proving subagent reported accidentally opening `run_audit.sh` while checking compile context. It did not run the script and did not modify it.
- Agent-created `.tmp` proof scratch and backup files were removed. The sandbox-managed `logs/.tmp` mount was recreated/busy during tool execution and could not be fully removed from inside the session; it contains no proof scratch or Coq artifacts created for the case.

## Final Status

- No contract_program_mismatch_blocker was found.
- Final symexec succeeded.
- Dependency-ordered `coqc` succeeded through `p052_below_threshold_goal_check.v`.
- Formal `p052_below_threshold_proof_manual.v` has no `Admitted.` or `Axiom` and contains only the four witness proof lemmas.
