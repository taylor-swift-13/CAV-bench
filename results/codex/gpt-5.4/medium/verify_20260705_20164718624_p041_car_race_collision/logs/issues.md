## Issues

1. Broken Coq import in the staged C annotation.
   The formal C imported `coins_41`, but no such module existed in the active case workspace. I replaced only the annotation import with the case-local lib path and added `p041_car_race_collision_lib.v` defining `problem_41_spec_z`.

2. Manual proof obligations were generated after symexec.
   `p041_car_race_collision_proof_manual.v` contained two admitted obligations: one safety witness and one return witness. Both were discharged with direct proofs over the generated entailments.

3. `qcp-mcp` was not available from the exposed tool surface.
   The annotation subagent could only gather direct `symexec` evidence on scratch, not a successful `qcp-mcp` session. Final runner acceptance was therefore validated through the required formal mirror workflow: source-integrity check, symexec, and dependency-ordered `coqc`.

## References Read

- `QCP_examples/LLM_bench/Algorithms/coin_change/coin_change.c`
- `QCP_examples/LLM_bench/Algorithms/house_robber/house_robber.c`

## Outcome

- Executable C preserved.
- Contract preserved.
- Symexec succeeded.
- `deps/p041_car_race_collision.v`, `p041_car_race_collision_lib.v`, `p041_car_race_collision_goal.v`, `p041_car_race_collision_proof_auto.v`, `p041_car_race_collision_proof_manual.v`, and `p041_car_race_collision_goal_check.v` compiled successfully in dependency order.
- No `Admitted` or extra `Axiom` remained in the formal hand-written files.
- No forbidden lemma was used in `p041_car_race_collision_proof_manual.v` or `p041_car_race_collision_lib.v`.
