# Issues — verify_20260711_18374530137_p008_sum_product

Target function: `p008_sum_product` (compute sum and product of an int array,
return a freshly malloc'd `[sum, product]` array of size 2).

## Spec understood (from read-only deps `p008_sum_product.v`)
- `problem_8_spec l s p := s = fold_left Z.add l 0 /\ p = fold_left Z.mul l 1`.
- `prefix_sum l i := fold_left Z.add (sublist 0 i l) 0`.
- `prefix_product l i := fold_left Z.mul (sublist 0 i l) 1`.
- `prefix_sum_product_int_range l n := forall i, 0<=i<=n -> INT_MIN <= prefix_sum l i <= INT_MAX /\ INT_MIN <= prefix_product l i <= INT_MAX`.
  This precondition is exactly what makes the accumulating `sum += a[i]` /
  `product *= a[i]` overflow-safe: the value after step `i` equals the prefix at `i+1`.

## Annotation (predicate-first loop invariant)
Only a single `Inv Assert` was added before the `for` loop (program + contract
untouched). It exposes the hidden loop state as mathematical predicates:
- `sum == prefix_sum(lv, i)` and `product == prefix_product(lv, i)` (processed prefix);
- bounds `0 <= i <= numbers_size0`, `Zlength(lv) == numbers_size0`;
- carried facts `list_int_range(lv)`, `prefix_sum_product_int_range(lv, numbers_size0)`;
- ownership of both live heap resources: `IntArray::full(numbers, numbers_size, lv)`
  and the malloc'd output `IntArray::undef_full(out, 2)` (must be framed through the loop).

Reference examples used for style: `QCP_examples/QCP_demos_LLM/sum.c` (`arr_sum_for`,
prefix `ret == sum(sublist(0,i,l))`), `QCP_examples/QCP_demos_LLM/array_cases.c`
(malloc'd undef array + element writes), `.../maximum_subarray.c` (prefix-predicate
invariant). Proof idioms taken from `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`,
`.../maximum_subarray_proof_manual.v`, `.../simple_arith/Always_pos_proof_manual.v`,
`.../eval_proof_manual.v`.

## symexec
- First run succeeded immediately; the two post-loop direct writes
  `out[0]=sum; out[1]=product` are handled automatically by the array strategies
  (undef_full -> missing_i / undef_seg -> full), no extra annotation needed.
- Manual obligations generated in `proof_manual.v`: `safety_wit_5`, `safety_wit_6`
  (overflow of `sum+a[i]`, `product*a[i]`), `entail_wit_1` (loop init),
  `entail_wit_2` (loop step), `return_wit_1` (post-condition + array fold).
- `proof_auto.v` is QCP-generated with `Admitted` stubs by design; left untouched.

## proof_manual (all discharged, no Admitted)
Six small, fully-proved local lemmas about the specs
(`prefix_sum_zero/…_product_zero/…_step/…_all`) built from library lemmas
`sublist_split`, `sublist_single`, `sublist_self`, `fold_left_app`. Then:
- `safety_wit_5/6`: instantiate `prefix_sum_product_int_range` at `i+1`; use the
  `_step` lemmas so `sum+a[i] = prefix_sum(i+1)` / `product*a[i] = prefix_product(i+1)`.
- `entail_wit_1`: derive `Zlength lv = numbers_size0` via `IntArray.full_Zlength`;
  `prefix_*_zero` for the base case.
- `entail_wit_2`: `subst`, `prefix_*_step` for preservation.
- `return_wit_1`: fold the two written cells into `IntArray.full out 2 [sum;product]`
  via `seg_single`/`seg_merge_to_seg`/`seg_to_full`; `prefix_*_all` (with `i =
  Zlength lv`) to close `problem_8_spec`.

### Only real failure hit and fix
- `seg_merge_to_seg` initially failed: `seg_single` produced index bounds `0+1` /
  `1+1` (un-normalized), so the merge pattern `seg out 0 1 _ ** seg out 1 2 _`
  did not match. Fixed by `replace (0+1) with 1 by lia. replace (1+1) with 2 by lia.`
  before the merge.

## Verification
- Full dependency-ordered coqc sequence passes: deps -> goal -> proof_auto ->
  proof_manual -> goal_check.
- `Print Assumptions` on the manual lemmas shows only the standard QCP/Coq
  framework axioms (`propositional_extensionality`, `functional_extensionality_dep`,
  `sizeof_front_end_type`, `eval_addr_expr`); no admitted VC axioms — genuine proofs.
- Re-running symexec does not clobber `proof_manual.v` ("file already exists" →
  not updated), so manual proofs survive runner re-check.

No `contract_program_mismatch_blocker`: the contract matches the program semantics.
