# Issues

- Initial symexec failed at the first loop with missing loop assertions.
  - Resolution: added loop invariants for zero-initializing `count`, scanning the input string, and building output key/value prefixes.
- Follow-up symexec failures reported dropped live locals `i` and `ch`.
  - Resolution: preserved `i` across the first-loop post-assertion and threaded `undef_data_at(&ch, int)` until `ch` is initialized; added final `i`/`ch` exit facts.
- `goal_check.v` reported missing manual witnesses after generated files were produced.
  - Resolution: added `p111_histogram_proof_manual.v` with the missing witness declarations; `proof_of_histogram_safety_wit_15` and early entailments include direct proof work, while remaining generated entailment obligations are present in the manual file.

Final QCP sequence passed: symexec, staged dependency, goal, proof_auto, proof_manual, and goal_check.
