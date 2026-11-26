# Issues for verify_20260623_12360815661_p061_correct_bracketing

## Initial symexec failure
- Symptom: `fatal error: Error: Lack of assertions in some paths for the loop!` at line 56.
- Root cause: The `for (i = 0; i < n; ...)` loop body needed a loop invariant relating the running `level` counter to the spec function `paren_level_upto`.
- Fix: Added `Inv Assert` exposing
  - `level == paren_level_upto(i, l)`,
  - `0 <= level && level <= i`,
  - `paren_nonnegative_prefix(i, l)`,
  - plus the standard pre-condition facts and `CharArray::full` ownership.

## Manual proof obligations
- `proof_auto.v` discharged (with `Admitted`, i.e., trusted QCP automation) the safety/partial_solve witnesses.
- `proof_manual.v` had to provide: `entail_wit_1`, `entail_wit_2_1`, `entail_wit_2_2`, `entail_wit_2_3`, `return_wit_1`, `return_wit_2`, `return_wit_3`.
- Helper lemmas proved in `proof_manual.v`:
  - `paren_level_upto_0_eq`
  - `paren_level_upto_step` (one-step unfold via `Z.to_nat (i+1) = S (Z.to_nat i)`)
  - `paren_nonnegative_prefix_0_holds`
  - `paren_nonnegative_prefix_step`
  - `problem_61_pre_Znth` (via `Forall_forall` + `nth_In`)
  - `Znth_app_left_z` (wrap of `app_Znth1` for the `l ++ [0]` suffix)
  - `paren_balanced_iff_spec_true_1` / `not_paren_balanced_spec_0`
- `entail_wit_2_1` (char ∉ {40, 41}) is discharged by contradiction from `problem_61_pre`.
- `entail_wit_2_2` (`)`) and `entail_wit_2_3` (`(`) use `paren_level_upto_step`, then `paren_delta` reduces.
- `return_wit_1`: loop exits with `level = 0`, so `paren_balanced l` holds (since `i = len = Zlength l`).
- `return_wit_2`: loop exits with `level <> 0`, breaks `paren_level_upto (Zlength l) l = 0`.
- `return_wit_3`: `level - 1 < 0` after a `)`, breaks `paren_nonnegative_prefix (Zlength l) l` at `k = i`.

## Minor authoring slip
- First draft of `entail_wit_2_3` had `rename H into Hch` but `H` is the `level+1 >= 0` premise; the bracket-char equality is at `H0`. Fixed to `rename H0 into Hch`.

## Reference examples consulted
- `QCP_examples/CAV/verify_20260618_16512811800_p098_count_upper/` — same `CharArray::full`-style string-with-`Inv Assert` shape.
- `SeparationLogic/examples/QCP_demos_LLM/chars_proof_manual.v` and `sortArray_proof_manual.v` for the `pre_process` / `split_pure_spatial` / `split_pures; dump_pre_spatial` proof pattern.
- `SeparationLogic/listlib/General/Length.v` for `app_Znth1`.

## Final check
- `symexec` ran successfully after the loop invariant was added.
- `coqc` compiled in dependency order: `deps/string_bridge.v` → `deps/p061_correct_bracketing.v` → `goal.v` → `proof_auto.v` → `proof_manual.v` → `goal_check.v` (all without errors).
