# Issues

Case: `p009_rolling_max`

## Encountered

- `qcp-mcp` was unavailable to phase subagents, so annotation checking used static quality review plus formal `symexec` from main.
- Initial invariant was too weak for three manual VCs:
  - `p009_rolling_max_entail_wit_2_2`: empty-prefix branch did not preserve `max == INT_MIN`.
  - `p009_rolling_max_return_wit_1` and `p009_rolling_max_return_wit_2`: return proofs lacked original argument aliases.
- One final `goal_check.v` compile attempt used a mistyped local load path and failed before compilation; rerunning the exact prompt command succeeded.

## Resolution

- Added predicate-first loop invariant over `problem_9_spec(sublist(0, i, lv), out_prefix)` and `prefix_max_at`.
- Strengthened the invariant with original parameter aliases and the precise empty-prefix max disjunction.
- Proved all seven manual witness lemmas in `p009_rolling_max_proof_manual.v`.
- Final `symexec` completed, and dependency-ordered `coqc` passed for dep, goal, proof_auto, proof_manual, and goal_check.

No contract/program mismatch was found.
