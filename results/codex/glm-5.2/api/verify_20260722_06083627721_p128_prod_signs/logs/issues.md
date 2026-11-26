# Issues Log: p128_prod_signs

## Case
- Input C: `QCP_examples/CAV/verify_20260722_06083627721_p128_prod_signs/verify_20260722_06083627721_p128_prod_signs.c`
- Target function: `p128_prod_signs`
- Spec: sum of magnitudes × product of signs; return -32768 for empty array

## Prior Work (from handoff)
- Annotation (loop invariant) added to C file by prior agent
- Symexec run successfully; goal/proof_auto/proof_manual/goal_check generated
- 2 of 12 manual VCs proved (abs_return_wit_1, abs_return_wit_2)
- Remaining 10 VCs had errors

## Root Cause: `Intros_p` Fact Ordering
The primary issue across 6 proofs was that `Intros_p` calls skipped the `arr_size_pre <> 0` precondition fact, shifting all subsequent hypothesis names by one position. This caused:
- `Hintrange` to actually hold `arr_size_pre = Zlength input_l` (not `prod_signs_int_range`)
- `Hprefix` to actually hold `i <= arr_size_pre` (not `prod_signs_prefix`)
- `prod_signs_prefix` fact left unintroduced in the goal

**Fix**: Added `Intros_p Hszneq0` for the `arr_size_pre <> 0` fact in: `partial_solve_wit_2_pure`, `safety_wit_7`, `safety_wit_13`, `entail_wit_2_1`, `entail_wit_2_2`, `entail_wit_2_3`.

## Secondary Issue: `problem_128_pre` (= `True`) Auto-Skipped
`Intros_p` automatically skips `problem_128_pre input_l` because it unfolds to `True`. This affected `entail_wit_1` and `return_wit_2`, which had an extra `Intros_p` call that failed.

**Fix**: Removed the extra `Intros_p Hpre` call in `entail_wit_1` and `return_wit_2`.

## Tactic-Level Fixes
1. **`apply` vs `rewrite` for step lemmas**: `apply sum_abs_prefix_step` failed on equality goals where LHS/RHS were swapped. Changed to `rewrite sum_abs_prefix_step by lia` in `safety_wit_7` and all three `entail_wit_2` proofs.

2. **`rewrite <- Hszlen` direction**: In `safety_wit_17` and `return_wit_1`, `rewrite <- Hszlen` tried to replace `Zlength input_l` (not present) instead of `arr_size_pre`. Changed to `rewrite Hszlen` (forward).

3. **`simpl` unfolding `fold_right`/`map`**: In `return_wit_1` non-nil case, `simpl` before `rewrite <- Hsum` changed `fold_right Z.add 0 (map Z.abs (h::t))` to `Z.abs h + fold_right ...`, breaking the pattern match. Fixed by doing `rewrite Hsum, Hprods` BEFORE `simpl`.

4. **`Z.mul_*` rewrites**: In `entail_wit_2_*` proofs, explicit `Z.mul_opp_r`/`Z.mul_1_r`/`Z.mul_0_l` rewrites failed because `simpl` in the `Hsgn` assertion normalized `-1` to `Zneg xH`. Replaced with `lia`, which handles multiplication by constants correctly.

5. **`entail_wit_2_3` `rewrite Hp` failure**: The goal `0 = prod_sgn_prefix (i+1) input_l` doesn't contain `prods`, so `rewrite Hp` (replacing `prods`) failed. Removed `rewrite Hp` and used `rewrite prod_sgn_prefix_step by lia` directly.

6. **`return_wit_2` contradiction**: Original proof used `eq_sym Hszlen` to assert `Zlength (h::t) = 0`, but `Hszlen : arr_size_pre = Zlength (h::t)` doesn't directly give that. Fixed by using `lia` (from `Heq0` and `Hszlen`) and `Zlength_nonneg` to derive the contradiction.

7. **`safety_wit_17` `destruct (Hsumrange ...)` failure**: `destruct` on a `->` type (not inductive) failed. Replaced with `apply (Hsumrange (Zlength input_l)). lia.`

8. **`safety_wit_17` case split**: `rewrite H` after `destruct H` failed because `H` was consumed. Fixed with `subst prods; rewrite ?Z.mul_0_r, ?Z.mul_1_r, ?Z.mul_opp_r; ...; lia.`

## Key Learning
`lia` in Coq 8.20 (this QCP setup) CAN handle multiplication by constants (e.g., `p * (-1) = -p`, `p * 0 = 0`, `p * 1 = p`). The prior agent's claim that "lia cannot handle multiplication" was likely due to `simpl` unfolding `Z.mul` to `match` expressions, not a `lia` limitation.

## Files Modified
- `p128_prod_signs_proof_manual.v` (only this file; C annotation was already correct from prior work)

## Final Status
All 12 manual VCs proved. Full compilation chain (deps → goal → proof_auto → proof_manual → goal_check) passes with exit code 0.
