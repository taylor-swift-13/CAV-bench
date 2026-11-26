# Issues

- Initial staged C had function-level spec but no loop invariant for the output array construction. Fixed by adding predicate-first assertions and an `Inv Assert` tracking `compare_prefix(i, game_l, guess_l, output_prefix)`, initialized output prefix, and undefined suffix.
- `qcp-mcp` was not exposed to the annotation subagent. The subagent used local QCP checking on scratch; the accepted annotation then passed official `linux-binary/symexec`.
- Generated `p152_compare_proof_manual.v` contained nine admitted manual obligations. All were discharged with helper-free witness proofs in the official manual. Pure prefix/spec reasoning was kept local inside proof bodies.
- One final `goal_check` compile attempt used a mistyped load path `listLib`; rerunning the exact runner load path with `listlib` passed.

Final Result: Success
