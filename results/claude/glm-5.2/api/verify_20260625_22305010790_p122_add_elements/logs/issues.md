# Issues Log

## Case: p122_add_elements

### Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!"
- **Location**: `verify_20260625_22305010790_p122_add_elements.c:35:4` (for loop)
- **Root cause**: The C file had no `Inv Assert` for the `for` loop
- **Fix**: Added `Inv Assert` with:
  - `@pre` bridges: `arr == arr@pre`, `arr_size == arr_size@pre`, `k == k@pre`
  - Range constraints: `0 <= i && i <= k`, `1 <= arr_size`, `1 <= k && k <= arr_size`
  - Array length: `arr_size == Zlength(lv)`
  - Key logical property: `s == sum_two_digit_upto(i, lv)` (sum of two-digit elements up to index i)
  - Overflow hypothesis: `sum_two_digit_int_range(k, lv)`
  - Spatial: `IntArray::full(arr, arr_size, lv)`
- **Reference**: `QCP_examples/QCP_demos_LLM/sum.c` (array sum loop invariant pattern)

### Issue 2: proof_manual.v had 6 Admitted witnesses
- **Witnesses**: safety_wit_6, entail_wit_1, entail_wit_2_1, entail_wit_2_2, entail_wit_2_3, return_wit_1
- **Fix**: Proved all 6 witnesses:
  1. `safety_wit_6`: Used `sum_two_digit_int_range` instantiated at `i` to get overflow bounds
  2. `entail_wit_1`: Solved by `pre_process` automatically (initialization: `sum_two_digit_upto(0, lv) = 0`)
  3. `entail_wit_2_1`: Loop step when element in [-99, 99] — proved `s + arr[i] = sum_two_digit_upto(i+1, lv)` by unfolding `sum_two_digit_upto_nat`, using `Z2Nat.inj_succ` for `Z.to_nat(i+1) = S(Z.to_nat i)`, and showing the boolean condition is true
  4. `entail_wit_2_2`: Loop step when element < -99 — condition false, sum unchanged
  5. `entail_wit_2_3`: Loop step when element > 99 — condition false, sum unchanged
  6. `return_wit_1`: Connected `sum_two_digit_upto(k, lv)` to `problem_122_spec` by proving a helper lemma by induction on nat: `sum_two_digit_upto_nat n l = fold_left Z.add (filter is_at_most_two_digits (sublist 0 (Z.of_nat n) l)) 0`, using `sublist_split`, `sublist_single`, `filter_app`, `fold_left_app`, and the equivalence `is_at_most_two_digits x ↔ (-99 <=? x) && (x <=? 99)`

### Issue 3: Coq lemma name differences
- `Z.of_nat_to_nat` → `Z2Nat.id`
- `Z.of_nat_succ` → `Nat2Z.inj_succ` (gives `Z.of_nat (S n) = Z.succ (Z.of_nat n)`, then `replace` with `+ 1`)
- `Z.ltb_gt` → `Z.ltb_ge`
- `&&` in `sac` scope conflicts with `bool_scope` — used `%bool` annotation

### Issue 4: `>` vs `<` notation
- `Znth i lv 0 > 99` (i.e. `Z.gt`) not directly unifiable with `99 < Znth i lv 0` (i.e. `Z.lt`)
- Fixed by using `lia` instead of `exact H`

### Final status
All 5 compilation steps pass: deps → goal → proof_auto → proof_manual → goal_check
No `Admitted` or `Axiom` in proof_manual.v.
