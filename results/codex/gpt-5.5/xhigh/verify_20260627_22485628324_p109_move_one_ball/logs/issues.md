# Issues

- Annotation gap: the staged C had only a function contract, so symexec needed a loop invariant and post-loop assertions. Fixed by adding a predicate-first invariant for `num == count_descents_prefix(i, input_l)` and assertions connecting the wrap-around comparison to `cyclic_descents(input_l)`.
- Tooling note: `qcp-mcp` and `rocq-mcp` were not exposed in this runner session. Phase subagents used scratch-local `symexec` / `coqc` fallback and reported the fallback explicitly.
- Proof obligations: generated `p109_move_one_ball_proof_manual.v` had 10 admitted manual witnesses. Fixed with direct witness proofs only; no helper libraries, no new imports, no top-level helper lemmas.
- Command issue: one manual compile rerun used a mistyped `-R listLib ListLib` path and failed. Reran the exact prompt command with `-R listlib ListLib`, which passed.
- No contract/program mismatch was found.

Final Result: Success
