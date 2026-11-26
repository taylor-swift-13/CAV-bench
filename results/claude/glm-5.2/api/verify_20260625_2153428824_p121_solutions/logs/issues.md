# Issues Log

## Case: p121_solutions (verify_20260625_2153428824_p121_solutions)

### Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!" at line 35.
- **Root cause**: The for-loop `for (i = 0; i * 2 < lst_size; i++)` had no `Inv Assert`.
- **Fix**: Added `Inv Assert` with key invariant `s == sum_odd_at_even_upto(i, lv)`, bounds `0 <= i && 2 * i <= lst_size + 1`, `@pre` bridges, and `IntArray::full(lst, lst_size, lv)`.

### Issue 2: QCP annotation syntax — function call
- **Symptom**: symexec failed with "bison: syntax error, unexpected PT_IDENT" at `sum_odd_at_even_upto i lv`.
- **Root cause**: Used Coq-style curried application instead of QCP comma-parenthesis syntax.
- **Fix**: Changed `sum_odd_at_even_upto i lv` to `sum_odd_at_even_upto(i, lv)`.

### Issue 3: proof_manual.v — `simpl` too aggressive for entail_wit_2_1/2_2
- **Symptom**: `rewrite H` failed after `simpl` because `simpl` partially evaluated `2 * i` into a `match` expression, preventing `replace (2 * i) with (i * 2)` from matching.
- **Root cause**: `simpl` unfolded `Z.mul` on `Z.of_nat`, changing the syntactic form.
- **Fix**: Used `assert (Hstep : ...)` to isolate the `sum_odd_at_even_upto (i+1)` unfolding, then `rewrite Hstep` to use the result without `simpl` in the main proof body.

### Issue 4: proof_manual.v — nat scope conflicts in return_wit_1
- **Symptom**: `>=` and `*` operators in assertions were parsed in Z_scope instead of nat scope, causing type errors.
- **Root cause**: `Z_scope` was open, overriding nat-level operators.
- **Fix**: Used `%nat` scope annotations for nat-level comparisons, e.g., `(2 * Z.to_nat i >= length lv)%nat`.

### Issue 5: proof_manual.v — decision procedure not found
- **Symptom**: `Z.le_gt_dec`, `Zle_dec`, `Peano_dec.le_lt_dec` not found in the environment.
- **Fix**: Used `Z.leb` (boolean comparison) with `Z.leb_le`/`Z.leb_gt` to convert to propositions.

### Issue 6: proof_manual.v — rewrite direction in return_wit_1 second case
- **Symptom**: `rewrite <- H7` before `rewrite (Hext ...)` failed because the goal didn't contain the target subterm.
- **Root cause**: Needed `rewrite H7` (left-to-right) to replace `s` with `sum_odd_at_even_upto_nat (Z.to_nat i) lv` first, then apply `Hext`.
- **Fix**: Changed to `rewrite H7` then `rewrite (Hext (length lv) (Z.to_nat i) lv)`.

### Final resolution
All 5 manual proof obligations discharged with real proofs. Full final-check sequence (deps → goal → proof_auto → proof_manual → goal_check) passes.
