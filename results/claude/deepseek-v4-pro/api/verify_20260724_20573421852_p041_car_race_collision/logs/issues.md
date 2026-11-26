# Issues

## Issue 1: `entailer` tactic not found
- **Symptom**: `Error: The reference entailer was not found in the current environment.`
- **Location**: `p041_car_race_collision_proof_manual.v`, first attempt at line 28
- **Root cause**: The correct tactic name is `entailer!` (with exclamation mark), defined in `CommonAssertion.v` and exported by `SeparationLogic.v`.
- **Resolution**: Replaced all `entailer.` with `entailer!.`.

## Issue 2: `entailer!` fully solves some goals
- **Symptom**: `Error: No such goal.` on subsequent lines after `entailer!.`
- **Location**: `p041_car_race_collision_proof_manual.v`, split_goal_1 and split_goal_2 proofs
- **Root cause**: `entailer!` resolves both the spatial and pure parts of single-conjunct entailments. The split goals have only one pure assertion on the RHS, and `entailer!` can use the available hypotheses to close them.
- **Resolution**: Removed extra post-`entailer!` steps for split_goal_1 and split_goal_2, and for the main safety_wit_1. The return_wit goals still need the manual `Z2Nat.inj_mul` rewrite after `entailer!` because `entailer!` only resolves the separation logic entailment part, leaving the pure `problem_41_spec_z` obligation.

## Verification Summary
- The program computes `return n*n` and the spec requires `problem_41_spec_z(n@pre, __return)`, which expands to `Z.to_nat (n*n) = Z.to_nat n * Z.to_nat n`.
- Since `n >= 0` (from `Require`) and `n*n <= INT_MAX`, both `n` and `n*n` are non-negative, so `Z2Nat.inj_mul` applies.
- All 5 manual proof obligations were discharged with genuine proof work.
- Full QCP final-check sequence (deps → goal → proof_auto → proof_manual → goal_check) compiled successfully.