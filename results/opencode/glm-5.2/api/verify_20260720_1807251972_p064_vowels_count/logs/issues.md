# Issues Log

## Case: p064_vowels_count

### Issue 1: Missing loop invariant
- **Symptom**: The C file had no `Inv Assert` for the counting loop.
- **Fix**: Added `Inv Assert` with `count == count_regular_vowels_upto(i, l)` as the key logical property, plus range facts, `Zlength(l) == len`, and `CharArray::full` resource.

### Issue 2: Safety witnesses require count bounds
- **Symptom**: 12 safety witnesses needed `count + 1 <= INT_MAX`, which requires proving `0 <= count <= len` from `count = count_regular_vowels_upto(i, l)`.
- **Fix**: Proved helper lemmas `count_regular_vowels_list_nonneg`, `count_regular_vowels_list_bounded`, and `count_regular_vowels_upto_bounds` to establish the bounds, then `lia`.

### Issue 3: Loop invariant preservation requires step lemma
- **Symptom**: 11 entail witnesses (2_1 through 2_11) needed `count + 1 = count_regular_vowels_upto(i+1, l)` (vowel case) or `count = count_regular_vowels_upto(i+1, l)` (non-vowel case).
- **Fix**: Proved `count_regular_vowels_upto_step` lemma connecting `count_regular_vowels_upto(i+1, l)` to `count_regular_vowels_upto(i, l) + (if is_regular_vowel (Znth i l 0) then 1 else 0)`, using `firstn_S_cons` and `Znth_app_l0` helpers. For non-vowel case, used `is_regular_vowel_false` with `Z.eqb_neq`.

### Issue 4: Return witnesses require spec unfolding
- **Symptom**: 4 return witnesses needed `problem_64_spec l (count ± 1)`, requiring unfolding the spec and connecting `count_regular_vowels_upto` to `count_regular_vowels_list` and `last_y_add`.
- **Fix**: Proved `count_regular_vowels_upto_complete` (for `i = len` case) and `last_y_add_121/89/0_nonneg/0_noty` helpers. Used `eapply` with a helper lemma for `return_wit_3` to avoid `match goal with` issues with `<=` notation.

### Issue 5: Load path conflict with p066 workspace
- **Symptom**: `coqc` reported "Required library string_bridge matches several files" due to p066 workspace `.vo` files in the `-R examples SimpleC.EE` load path.
- **Fix**: Removed stale `.vo`/`.glob` artifacts from p066 workspace and recompiled all p064 files from scratch.

### Issue 6: `subst` choosing wrong hypothesis
- **Symptom**: In `return_wit_3_proof` helper, `subst n` used `Hzl : Zlength l = n` instead of `Hn0 : n = 0`, clearing `Hzl`.
- **Fix**: Replaced `subst n` with `rewrite Hn0 in *; clear Hn0` to preserve `Hzl`.

### Final status
All 28 manual VCs discharged with real proofs. No `Admitted` or extra `Axiom` in `proof_manual.v`. Full compilation sequence passes.
