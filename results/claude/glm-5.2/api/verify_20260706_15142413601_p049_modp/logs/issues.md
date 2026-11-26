# Issues Log — p049_modp

## Case Summary
- **Input**: `p049_modp.c` — computes `2^n mod p` via iterative doubling
- **Target function**: `modp(n, p)`
- **Contract**: `problem_49_pre(n, p)` / `problem_49_spec(n, p, output)` from deps `p049_modp.v`

## Issue 1: Missing `coins_49` module
- **Symptom**: `coqc p049_modp_goal.v` failed with `Cannot find a physical path bound to logical path coins_49.`
- **Root cause**: The C annotation `/*@ Import Coq Require Import coins_49 */` references a module `coins_49` that was not staged in the Coq directory. Other CAV cases (e.g., `coins_41.v`) have a corresponding `coins_XX.v` file created during verification.
- **Fix**: Created `coins_49.v` in the active QCP Coq directory with definitions matching the deps `p049_modp.v`, but using `Z.rem` (C/C++ modulo `%`) instead of `Z.modulo` to match the separation logic framework's `%` notation used in the generated goal/proof files.
- **Key files**: `coins_49.v`, deps `p049_modp.v` (read-only reference)

## Issue 2: Operator precedence — `%` vs `mod` vs scope delimiter
- **Symptom**: `assert (Hmod : 0 <= 2 ^ i mod p_pre < p_pre)` either failed with "Unknown scope delimiting key p_pre" (when using `%`) or produced wrong bounds (when `mod` precedence caused misparse).
- **Root cause**: In the `sac` scope, `%` is the C/C++ modulo (`Z.rem`), defined in `IntLib.v`. In proof scripts, `%` is interpreted as a Coq scope delimiter. Additionally, `mod` (Coq's `Z.modulo`) binds tighter than `^` (Z.pow), so `2 ^ i mod p_pre` parses as `2 ^ (i mod p_pre)`.
- **Fix**: Used `Z.rem` directly in `assert` statements (avoiding both `%` and `mod` notations), and derived bounds via `Z.rem_bound_pos` on the variable `out` (connected to `Z.rem` via `PreH4`).

## Issue 3: `Z.pow_succ_r` uses `Z.succ` not `+ 1`
- **Symptom**: `rewrite Z.pow_succ_r` failed with "Found no subterm matching `?M ^ Z.succ ?M`".
- **Root cause**: `Z.pow_succ_r` is stated as `a ^ Z.succ b = a * a ^ b`, but the goal has `2 ^ (i + 1)` where `i + 1` is `Z.add i 1`, not syntactically `Z.succ i`.
- **Fix**: Used `replace (i + 1) with (Z.succ i) by lia` before `apply Z.pow_succ_r`.

## Issue 4: `Z.mul_rem` expects `n <> 0`, not `n > 0`
- **Symptom**: `pose proof (Z.mul_rem (2^i) 2 p_pre Hp_pre)` failed with type mismatch.
- **Root cause**: `Z.mul_rem` takes `n <> 0` as its side condition, but `Hp_pre : p_pre > 0`.
- **Fix**: Used `assert (H : ... = ...) by (apply Z.mul_rem; lia)` which lets `lia` derive `p_pre <> 0` from `p_pre > 0`.

## Issue 5: `Z.rem_rem` rewrite generates side condition
- **Symptom**: `rewrite Z.rem_rem in H2` left an open goal.
- **Root cause**: `Z.rem_rem` requires `n <> 0`, generating a side condition.
- **Fix**: Used `rewrite Z.rem_rem in H2 by lia`.

## Issue 6: `split_pure_spatial` vs `split_pures`
- **Symptom**: `split_pure_spatial` failed on safety_wit_5 with "RHS must be (pure && spatial) or (spatial && pure)".
- **Root cause**: The safety witness goal has two pure propositions (`"P1" && "P2"`) with no spatial resource, so `split_pure_spatial` can't apply.
- **Fix**: Used `split_pures` instead.

## Issue 7: `pre_process` auto-resolves disjunctions
- **Symptom**: `Left`/`Right` failed after `pre_process` on disjunction goals.
- **Root cause**: `pre_process` automatically picks one side of the disjunction and introduces all `forall` variables.
- **Fix**: For simpler subgoals, used `aggressive_pre_process` which picks the right (strategy-applied) side with fewer conjuncts. For the split_goal proofs (no disjunction), used `pre_process` directly.

## Resolution
All issues resolved. All 9 manual proof obligations discharged with real proofs using standard Coq lemmas (`Z.rem_bound_pos`, `Z.rem_small`, `Z.mul_rem`, `Z.rem_rem`, `Z.pow_succ_r`, `Z.pow_0_r`) and tactics (`lia`, `ring`, `dump_pre_spatial`, `cancel emp`, `split_pures`, `split_pure_spatial`).

Final Result: Success
