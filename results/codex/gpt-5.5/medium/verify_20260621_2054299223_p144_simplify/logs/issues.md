# Issues

## Resolved

- Missing loop annotations prevented end-to-end verification of `p144_simplify`.
  - Fix: added predicate-first loop invariants and assertions carrying parsed prefix values with `parse_digits`, fraction facts from `fraction_parts`, string resources, and final product facts.
  - Validation: formal `symexec` reached the end of `p144_simplify`.

- Generated goal initially failed to compile because `ascii_range` was not visible.
  - Error: `The reference ascii_range was not found in the current environment`.
  - Fix: changed the C Coq import annotation to `Require Import string_bridge p144_simplify`.

- VC checking found missing carried bounds for `lenx` / `lenn`.
  - Affected witnesses: `p144_simplify_safety_wit_13`, `p144_simplify_safety_wit_29`, `p144_simplify_partial_solve_wit_5_pure`.
  - Fix: carried `0 <= lenx < INT_MAX`, `0 <= lenn < INT_MAX`, and corresponding `Zlength` equalities through invariants/asserts.

- Manual proof obligations were admitted after symexec.
  - Fix: proved all required manual witness lemmas in `p144_simplify_proof_manual.v`.
  - One stale duplicate manual lemma for `p144_simplify_partial_solve_wit_5_pure` was removed because `proof_auto.v` already provides it.

## Reference Material Used

- Repo verify skill: `../skills/verify/SKILL.md`
- QCP skills/docs listed in the runner prompt.
- Related examples searched: `QCP_examples/QCP_demos_LLM`, `SeparationLogic/examples/QCP_demos_LLM`, `tutorial`.

## Final Status

No contract/program mismatch was found.
