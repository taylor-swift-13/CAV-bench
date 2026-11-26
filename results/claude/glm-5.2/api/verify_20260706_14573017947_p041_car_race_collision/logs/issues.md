# Issues Log

## Case: p041_car_race_collision

### Issue 1: Missing `coins_41.v` spec module

**Symptom**: The C file declares `/*@ Extern Coq (problem_41_spec_z: Z -> Z -> Prop) */` and `/*@ Import Coq Require Import coins_41 */`, but no `coins_41.v` module existed in the case directory or deps.

**Root cause**: The deps file `p041_car_race_collision.v` defines `problem_41_spec` (nat version), but the C annotation uses `problem_41_spec_z` (Z version). The Z-version spec must be provided by a `coins_41` module (following the same pattern as p036_fizz_buzz's `coins_36.v`).

**Resolution**: Created `coins_41.v` in the case directory defining:
```coq
Definition problem_41_spec_z (n : Z) (output : Z) : Prop :=
  output = n * n.
```
This is a predicate-first mathematical property: the number of collisions when n cars drive left-to-right and n cars drive right-to-left equals n*n (each L-to-R car collides with each R-to-L car). Compiled `coins_41.vo` before compiling goal.v.

### Issue 2: `pre_process` closes all goals automatically

**Symptom**: Initial proof attempt used `dump_pre_spatial` after `pre_process`, but got "No such goal" error because `pre_process` already closed all goals.

**Root cause**: The VCs for this case are trivially dischargeable:
- `safety_wit_1_split_goal_1`: `n*n <= INT_MAX` is exactly PreH2
- `safety_wit_1_split_goal_2`: `INT_MIN <= n*n` follows from `0 <= n` (PreH1) and `INT_MIN <= 0`
- `return_wit_1_split_goal_1`: `problem_41_spec_z n (n*n)` unfolds to `n*n = n*n` (reflexivity)

`pre_process` includes enough automation (hypothesis matching + arithmetic) to close all these goals.

**Resolution**: Used `pre_process.` alone for split goals, and `right. pre_process.` for combined disjunction wits. Verified via test files that `pre_process` genuinely closes all goals (not just skipping them).

### Issue 3: `Right` (uppercase) vs `right` (lowercase)

**Symptom**: Using `Right` (uppercase) for the combined wit disjunctions gave error "Found no subterm matching `?e || ?e0`".

**Root cause**: `Right` (uppercase) is a separation logic framework tactic that works on `||` (SL disjunction within entailments), not on Coq's `\/` (top-level or). The combined wits use `\/` at the top level.

**Resolution**: Used `right` (lowercase, Coq standard tactic for `\/`). Confirmed this matches the p036_fizz_buzz proof pattern.

### Final state

- All 5 manual proof obligations discharged with real proofs (no Admitted, no Axiom, no Abort)
- Full run_audit.sh passes with `[audit] SUCCESS`
- No forbidden lemmas used
- Source integrity preserved (contract and executable C unchanged)
