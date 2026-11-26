# Issues

## Summary

- No contract/program mismatch blocker was found.
- Existing annotation and imported spec were accepted by the annotation quality gate.
- Symexec generated five manual proof obligations.
- Manual obligations were discharged in `p159_eat_proof_manual.v`.

## Encountered Issues

1. `p159_eat_proof_manual.v` initially contained five generated `Admitted` manual witnesses:
   - `p159_eat_safety_wit_6`
   - `p159_eat_safety_wit_10`
   - `p159_eat_safety_wit_12`
   - `p159_eat_return_wit_1`
   - `p159_eat_return_wit_2`

   Resolution: filled the arithmetic safety witnesses with `problem_159_pre` unfolding and `lia`; filled both return witnesses by choosing the concrete two-element result list, selecting the corresponding `problem_159_spec` branch, and folding/canceling the two-cell `IntArray.full` resource.

## Notes

- `proof_auto.v` still contains tool-generated `Admitted` lemmas, which are normal QCP generated output and were not edited.
- `p159_eat_goal.v` contains tool-generated `Axiom` declarations for witness plumbing, which were reviewed as generated output and were not edited.
- The only remaining `.tmp` path under logs is environment-owned sandbox metadata, not case proof scratch.
