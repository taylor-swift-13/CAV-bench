# Issues Log

## Case: p128_prod_signs

### Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!"
- **Cause**: The loop had no `Inv Assert` annotation.
- **Fix**: Added loop invariant with `prod_signs_prefix(i, input_l, sum, prods)` as the core mathematical property, plus `arr_size != 0`, bounds, and array resource.

### Issue 2: return_wit_1 unprovable without arr_size != 0
- **Symptom**: The return VC for the non-empty path couldn't distinguish empty from non-empty arrays.
- **Cause**: `arr_size_pre <> 0` was not carried through the loop invariant, so it was lost at loop exit.
- **Fix**: Added `arr_size != 0` to the loop invariant.

### Issue 3: Assert before abs() call needed
- **Symptom**: The `abs(current)` call precondition `INT_MIN < current && current <= INT_MAX` needed to be derived from `prod_signs_int_range`.
- **Fix**: Added Assert before `abs(current)` call to bridge `current == Znth(i, input_l, 0)` with `prod_signs_int_range`'s element bounds.

### Issue 4: Znth not declarable as Extern Coq
- **Symptom**: `Redefinition of Znth with a different type` when adding `(Znth: Z -> list Z -> Z -> Z)` to Extern Coq.
- **Cause**: `Znth` is already defined in the QCP standard library (listlib/Base/Positional.v).
- **Fix**: Removed the Extern Coq declaration for Znth; it's available from standard imports.

### Issue 5: List notation [x] interpreted as Z scope
- **Symptom**: `[Znth i input_l 0]` had type `Z -> Prop` instead of `list Z`.
- **Cause**: Z_scope was open, causing `[...]` to be parsed differently.
- **Fix**: Used `(x :: nil)%list` instead of `[x]`.

### Issue 6: Z.to_nat i < length l conversion
- **Symptom**: Could not directly prove `(Z.to_nat i < length input_l)%nat` from `i < Zlength input_l`.
- **Fix**: Used `Nat2Z.inj_lt` and `Z2Nat.id` lemmas to convert between Z and nat orderings.

### Issue 7: simpl turning Z.mul into match
- **Symptom**: `lia`/`nia` failed on goals involving `Z.mul (-1) x` because `simpl` turned it into a `match` expression.
- **Fix**: Used `destruct (fold_right Z.mul 1 (map Z.sgn l))` to eliminate the match before `lia`.

### Issue 8: ring failing in Hfr proof for Z.mul
- **Symptom**: `ring` failed in the `fold_right Z.mul` associativity proof because the IH was needed.
- **Fix**: Used explicit `induction l0. - cbn [fold_right]. rewrite Z.mul_1_l. reflexivity. - cbn [fold_right]. rewrite IHl0. ring.`

### Issue 9: rewrite Hfr matching wrong side
- **Symptom**: `rewrite Hfr` matched the LHS (which had `fold_right Z.add 0 ...`) instead of the RHS (which had `fold_right Z.add (Z.abs ...) ...`).
- **Fix**: Used explicit arguments: `rewrite (Hfr _ (Z.abs (Znth i input_l 0)))`.

### Issue 10: Z.sgn properties not directly available
- **Symptom**: `exact H` where `H : current < 0` couldn't prove `Z.sgn current = -1`.
- **Fix**: Used `destruct current; simpl in *; lia.` to case-split on Z constructors.

### Issue 11: return_wit_1 congruence failure
- **Symptom**: `congruence` failed because `simpl` simplified fold_right differently in goal vs hypotheses.
- **Fix**: Unfolded `sum_abs_prefix`/`prod_sgn_prefix` in Hsum/Hprods, rewrote Hsub, then used `simpl in Hsum, Hprods` before `rewrite Hsum, Hprods; reflexivity`.

Final Result: Success
