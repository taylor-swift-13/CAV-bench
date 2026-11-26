# Issues Log

## Case: p128_prod_signs (verify_20260721_01012924905_p128_prod_signs)

### Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop!" at the for loop.
- **Root cause**: The C file had no `Inv Assert` for the loop in `p128_prod_signs`.
- **Fix**: Added a loop invariant capturing:
  - `arr == arr@pre && arr_size == arr_size@pre`
  - `0 < arr_size` (needed for return_wit_1 to prove non-empty list)
  - `0 <= i && i <= arr_size`
  - `arr_size == Zlength(input_l)`
  - `prod_signs_prefix(i, input_l, sum, prods)`
  - `prod_signs_int_range(input_l)`
  - `IntArray::full(arr, arr_size, input_l)`

### Issue 2: return_wit_1 unprovable without `0 < arr_size`
- **Symptom**: The return_wit_1 VC lacked `arr_size <> 0`, making `problem_128_spec input_l (sum * prods)` unprovable when `arr_size = 0` (since `problem_128_spec [] 0` requires `0 = -32768`).
- **Fix**: Added `0 < arr_size` to the loop invariant, which propagates to the return VC hypotheses.

### Issue 3: `sac` scope conflicts with list and Z notations
- **Symptom**: `[x]` parsed as `Z -> Prop` instead of `list Z`; `*` parsed as separating conjunction instead of `Z.mul`.
- **Fix**: Used `(x :: nil)%list` for singleton lists and `Z.mul` explicitly for Z multiplication in helper lemmas.

### Issue 4: `simpl` over-reduces `Z.mul` and `fold_right`
- **Symptom**: `simpl` expanded `Z.mul (Zpos xH) x` into a match expression, preventing `rewrite Z.mul_1_l`; `simpl` also changed `fold_right` form in goal vs hypothesis.
- **Fix**: Used `destruct x; simpl; lia/ring` for base cases, `change` for explicit conversions, and `cbv beta iota` for let-reduction without unfolding `fold_right`.

### Issue 5: `match goal with` syntax in tactic branches
- **Symptom**: `.`-separated tactics inside `match goal with` branches caused parse errors.
- **Fix**: Used `;` to chain tactics within branches, or restructured to use `assert ... by` outside `match goal with`.

### Issue 6: `pre_process` required for `cancel` to match `IntArray.full`
- **Symptom**: `cancel (IntArray.full ...)` failed without `pre_process` normalization.
- **Fix**: Added `pre_process` before `split_pure_spatial` for proofs with spatial resources in conclusions.

### Issue 7: `Zlength_nil_inv` needed for empty-list case
- **Symptom**: `subst input_l` failed because `0 = Zlength input_l` is not a direct equality.
- **Fix**: Used `symmetry; apply Zlength_nil_inv` to convert `Zlength input_l = 0` to `input_l = nil`.

### Final state
- All 12 manual VCs proven with real proofs (no Admitted).
- 8 helper lemmas added to proof_manual.v (proven from first principles).
- Full final-check sequence compiles: deps -> goal -> proof_auto -> proof_manual -> goal_check.
