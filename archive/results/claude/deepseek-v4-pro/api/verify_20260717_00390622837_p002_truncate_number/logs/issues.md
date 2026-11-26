# Issues: p002_truncate_number

## Issues encountered

### 1. Manual proof obligations in proof_manual.v
- **Phenomenon**: symexec generated two manual obligations in proof_manual.v:
  - `proof_of_truncate_number_return_wit_1_split_goal_1` (pure proposition)
  - `proof_of_truncate_number_return_wit_1` (separation logic disjunction)
- **Location**: `p002_truncate_number_proof_manual.v`
- **Key error**: Both were `Abort`/`Admitted` after symexec generation.
- **Resolution**: 
  - Used `Z.rem_mod_nonneg` to prove `(numerator_pre % denominator_pre) = Z.modulo numerator_pre denominator_pre` for non-negative operands.
  - Used `Z.rem_nonneg` and `Z.rem_bound_pos` to prove bounds `0 <= (numerator_pre % denominator_pre) < denominator_pre`.
  - Used `pre_process`, `entailer!`, and the split_goal lemma for the separation logic disjunction.

### 2. Wrong tactic for disjunction branch
- **Phenomenon**: Used `Left.` (uppercase, separation logic tactic) instead of `left.` (lowercase, Coq tactic) for the disjunction in `truncate_number_return_wit_1`.
- **Key error**: `Found no subterm matching "?e || ?e0" in the current goal.`
- **Resolution**: Changed `Left.` to `left.` since the disjunction is a Coq-level `\/` in the definition, not a separation logic disjunction.