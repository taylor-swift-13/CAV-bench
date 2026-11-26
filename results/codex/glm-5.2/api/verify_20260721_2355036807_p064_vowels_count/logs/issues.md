# Issues Log: p064_vowels_count

## Case Overview
- **Input C**: `p064_vowels_count.c` (vowel counting: regular vowels a/e/i/o/u/A/E/I/O/U in loop, plus trailing y/Y check)
- **Mode**: direct proof
- **Target function**: `p064_vowels_count`
- **Total manual VCs**: 28 (12 safety + 1 init entailment + 10 vowel preservation + 1 nonvowel preservation + 4 return)

## Issues Encountered and Resolved

### 1. Duplicate proof definitions in proof_manual.v
- **Symptom**: `s_pre was not found in the current environment` at line 117
- **Root cause**: The file contained two overlapping sections — an old broken section (lines 109-254) referencing local variable names `s_pre`, `len`, `l`, `retval` directly in Ltac definitions, and a new section (lines 254-405) using pattern-matching `cancel_ca` Ltac. The old section's `solve_init`, `solve_preserve_vowel`, `solve_preserve_nonvowel`, and `solve_return_y` Ltacs all referenced variables by name, which failed because `pre_process` renames/abstracts assertions.
- **Fix**: Deleted the old broken section (lines 109-254), keeping only the new section with `cancel_ca` pattern-matching approach.

### 2. entail_wit_1 spatial part: variable equality rewrite
- **Symptom**: `entail_wit_1` had remaining open goals in the spatial branch
- **Root cause**: The spatial goal has `&("n") # Int |-> retval` on LHS and `&("n") # Int |-> len` on RHS, with pure fact `retval = len`. Using `pre_process` for the spatial branch didn't close it.
- **Fix**: Used `lazymatch goal with [ H : ?a = ?b |- context[?a] ] => rewrite H; cancel end` to find the equality hypothesis and rewrite before canceling spatial resources.

### 3. solve_preserve_vowel: wrong rewrite order
- **Symptom**: `Found no subterm matching "count_regular_vowels_upto i l" in the current goal`
- **Root cause**: `rewrite <- Hcv` was called before `rewrite (count_regular_vowels_upto_step ...)`. The goal had `count_regular_vowels_upto (i+1) l`, not `count_regular_vowels_upto i l`, so the rewrite couldn't find the subterm.
- **Fix**: Swapped the order — apply `count_regular_vowels_upto_step` first (to introduce `count_regular_vowels_upto i l`), then `rewrite <- Hcv`.

### 4. Znth_app_cons_zero: apply direction mismatch
- **Symptom**: `Unable to unify "Znth ?i (?l ++ 0 :: nil) 0 = Znth ?i ?l 0" with "Znth i l 0 = 85"`
- **Root cause**: `apply Znth_app_cons_zero` tried to unify the lemma's conclusion `Znth i (l ++ cons 0 nil) 0 = Znth i l 0` with the goal `Znth i l 0 = 85`, which don't match (the goal has a literal RHS, not a Znth term).
- **Fix**: Used `rewrite <- (Znth_app_cons_zero lv iv Hi0 Hizlen); exact Hnth` instead of `apply`. This rewrites `Znth iv lv 0` to `Znth iv (lv ++ cons 0 nil) 0` in the goal, making it match `Hnth`.

### 5. Pure part: lia can't handle non-arithmetic terms
- **Symptom**: `Cannot find witness` (lia failure) in the pure branch
- **Root cause**: After `split_pures; dump_pre_spatial`, some pure subgoals contained `count_regular_vowels_upto (i+1) l` or `Zlength l = len` which `lia` can't handle.
- **Fix**: (a) Added `rewrite Hstep` before `split_pure_spatial` to eliminate `count_regular_vowels_upto` calls. (b) Changed pure tactic from `lia` to `first [ assumption | lia | reflexivity ]` to handle non-arithmetic facts (e.g., `Zlength l = len`, `ascii_range l`, `forall k, ...`) via `assumption`.

### 6. Return VCs: complex spec unfolding
- **Symptom**: Return VC proofs failed because pure part involved `count_regular_vowels_list` and `last_y_add` terms
- **Root cause**: After `unfold problem_64_spec, last_y_add`, the pure goal has `count + 1 = count_regular_vowels_list l + (if Z.eqb (Zlength l) 0 then 0 else if is_y (Znth ...) then 1 else 0)` which `lia` can't handle.
- **Fix**: Added `assert (Hceq : cv = count_regular_vowels_list lv)` (proven via `Hfull`, `Hieq`, `Hcv`) before `split_pure_spatial`. In the pure part: `simpl; rewrite Hzlen, Hy2, <- Hceq; destruct (Z.eqb n 0) eqn:En; [apply Z.eqb_eq in En; lia |]; cbn; lia` — evaluates `is_y` on concrete vowel values via `cbn`.

### 7. return_wit_3: Hl0 assertion order
- **Symptom**: `Found no subterm matching "len" in the current goal`
- **Root cause**: `rewrite <- Hzlen` was called on goal `lv = nil` which doesn't contain `len`.
- **Fix**: Changed to `apply Zlength_nil_inv; rewrite Hzlen; exact Hn0` — first `apply Zlength_nil_inv` to change goal to `Zlength lv = 0`, then `rewrite Hzlen` to get `n = 0`, then `exact Hn0`.

### 8. return_wit_4: is_y contradiction
- **Root cause**: Need to prove `is_y x = false` when `x <> 121` and `x <> 89`
- **Fix**: `unfold is_y in *; destruct (Z.eqb x 121) eqn:E121; [apply Z.eqb_eq in E121; contradiction | simpl]; destruct (Z.eqb x 89) eqn:E89; [apply Z.eqb_eq in E89; contradiction | simpl; lia]`

## Reference Examples Consulted
- `SeparationLogic/examples/QCP_demos_LLM/sortArray_proof_manual.v` — `cancel` tactic usage, `split_pures; dump_pre_spatial` pattern
- `SeparationLogic/examples/QCP_demos_LLM/bst_insert_proof_manual.v` — spatial cancel with rewrite
- `SeparationLogic/SeparationLogic/CommonAssertion.v` — `pre_process`, `cancel`, `split_pure_spatial`, `sepcon_cancel` tactic definitions
