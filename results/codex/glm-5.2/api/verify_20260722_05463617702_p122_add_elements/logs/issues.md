# Issues Log — p122_add_elements

## Case Summary

- **Input C**: `p122_add_elements.c` — sum of elements in [-99, 99] from first k elements of array
- **Target function**: `p122_add_elements`
- **Proof type**: direct proof

## Issue 1: Missing loop invariant

- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!"
- **Root cause**: The staged C file had function-level `Require`/`Ensure` but no `Inv Assert` for the `for` loop
- **Fix**: Added a predicate-first loop invariant expressing `s == sum_two_digit_upto(i, lv)`, carrying forward precondition facts (`@pre` bridging, array length, range constraints, `sum_two_digit_int_range`), and preserving `IntArray::full(arr, arr_size, lv)`
- **Reference**: `QCP_examples/QCP_demos_LLM/sum.c` `arr_sum_for` invariant pattern

## Issue 2: `&&` scope conflict in proof_manual.v

- **Symptom**: `assert (Hcond : Z.leb (-99) x && Z.leb x 99 = true)` failed with "expected type model -> Prop"
- **Root cause**: The `sac` scope (separation logic) shadows `&&` as a spatial conjunction operator; boolean `&&` (`andb`) must be written explicitly
- **Fix**: Used `andb` explicitly in type annotations and `destruct` terms inside the return witness proof

## Issue 3: `Z.to_nat (i + 1)` not matching `Z.to_nat (Z.succ i)`

- **Symptom**: `rewrite Z2Nat.inj_succ by lia` failed — "Found no subterm matching Z.to_nat (Z.succ ?)"
- **Root cause**: `i + 1` and `Z.succ i` are definitionally equal but not syntactically identical for `rewrite`
- **Fix**: Added `replace (i + 1) with (Z.succ i) by reflexivity` before the rewrite

## Issue 4: `assumption` failing on `>=` vs `<=`

- **Symptom**: `apply Z.leb_le; assumption` failed to find `-99 <= x` when hypothesis was `x >= -99`
- **Root cause**: Scope/notation mismatch between `Z.ge` and `Z.le` forms
- **Fix**: Used `lia` instead of `assumption` after `apply Z.leb_le`

## Manual Witness Proofs

Six witnesses required manual proof in `p122_add_elements_proof_manual.v`:

1. **safety_wit_6**: Overflow safety for `s += arr[i]` — discharged via `sum_two_digit_int_range` specialized at `i`
2. **entail_wit_1**: Loop entry (i=0, s=0) — auto-proven by `pre_process` (`sum_two_digit_upto(0, lv) = 0` by definition)
3. **entail_wit_2_1**: Loop step when `arr[i]` in [-99, 99] — proved `sum_two_digit_upto(i+1, lv) = sum_two_digit_upto(i, lv) + arr[i]` by unfolding the Fixpoint
4. **entail_wit_2_2**: Loop step when `arr[i] < -99` — proved `sum_two_digit_upto(i+1, lv) = sum_two_digit_upto(i, lv)` (else branch)
5. **entail_wit_2_3**: Loop step when `arr[i] > 99` — same as 2_2
6. **return_wit_1**: Loop exit — proved `sum_two_digit_upto(k, lv) = fold_left Z.add (filter is_at_most_two_digits (sublist 0 k lv)) 0` by induction on nat, using `sublist_split`, `sublist_single`, `filter_app`, `fold_left_app`, and the equivalence `is_at_most_two_digits x ↔ -99 <= x <= 99`

No `Admitted` or `Axiom` in proof_manual.v. No helper lemmas or top-level definitions.

