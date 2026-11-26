# Issues

## Resolved

- The generated Coq initially imported bare `coins_41`, but the active staged dependency only provides `deps/p041_car_race_collision.v`. `p041_car_race_collision_goal.v` therefore failed to compile with `Cannot find a physical path bound to logical path coins_41`.
- Kept the original executable body and function contract semantics intact. Added a case-local mathematical bridge `p041_car_race_collision_lib.v` defining `problem_41_spec_z input output := output = input * input`, and changed only the annotation import to that bridge.
- Reran symexec successfully. QCP preserved the existing manual file, so the stale manual import was updated and both manual witness obligations were proved.
- `qcp-mcp` was unavailable to the annotation subagent in this environment; the subagent used direct scratch symexec fallback and reported the limitation.

## Final Checks

- Symexec reached end of `car_race_collision`.
- Coq compile passed for case-local lib, staged dep, goal, proof_auto, proof_manual, and goal_check.
- Manual proof and case-local lib contain no `Admitted.` or extra `Axiom`.
- Forbidden lemma scan found no matches in manual proof or case-local lib.
- Case-owned `.tmp` and `.aux` artifacts were removed. A sandbox-managed `logs/.tmp` mount remained busy during tool execution; it is not a QCP phase scratch artifact.

Final Result: Success
