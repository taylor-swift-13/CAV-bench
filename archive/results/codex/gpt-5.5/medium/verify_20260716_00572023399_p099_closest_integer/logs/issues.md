# Issues

## Resolved

- Generated `p099_closest_integer_proof_manual.v` contained admitted manual witnesses and diagnostic `*_split_goal_*` aborted lemmas.
  - Resolution: removed diagnostic aborted lemmas from the manual proof file and proved all manual witnesses directly.
  - Safety witnesses use `problem_99_pre_ratio` integer bounds.
  - Return witnesses unfold `problem_99_spec_ratio` and `round_away_99`, then prove the exact branch selected by the C remainder tests.

- Initial generic return proof script dropped or failed to use branch-specific arithmetic facts after `entailer!`.
  - Resolution: assert the pure `problem_99_spec_ratio` fact before `entailer!`, using explicit boolean branch splits.

## References Read

- `../skills/verify/SKILL.md`
- QCP official skill files under `.agents/skills/` requested by the prompt.
- QCP docs requested by the prompt, including annotation, spec-quality, proof tactic, and final-check guidance.
- Relevant proof-style references searched in `SeparationLogic/examples/QCP_demos_LLM` and `SeparationLogic/examples/LLM_bench`.

## Blockers

None. No `contract_program_mismatch_blocker` was found.
