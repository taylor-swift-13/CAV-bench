# Issues Log: p085_add

## Case Summary
- Function: `p085_add` — sums even elements at odd indices in an integer array.
- Verification mode: direct proof.
- The deps file (`deps/p085_add.v`) already contained all required spec definitions: `sum_even_at_odd_upto`, `add_int_range`, `problem_85_pre`, `problem_85_spec`.

## Issue 1: Missing loop invariant
- **Symptom**: The annotated C file had no `Inv Assert`, so symexec could not generate loop-related VCs.
- **Root cause**: The C file was staged without a loop invariant.
- **Fix**: Added `Inv Assert` with:
  - `0 <= i` and `i * 2 <= lst_size` (bounds for safety and exit reasoning)
  - `s == sum_even_at_odd_upto(i, lv)` (key invariant connecting running sum to spec function)
  - `IntArray::full(lst, lst_size, lv)` (memory resource preservation)
  - `@pre` bridge and preserved preconditions.

## Issue 2: Annotation syntax — function application
- **Symptom**: symexec parse error at `sum_even_at_odd_upto i lv`.
- **Root cause**: QCP annotations use C-style parentheses for function application, not Coq-style juxtaposition.
- **Fix**: Changed to `sum_even_at_odd_upto(i, lv)`.

## Issue 3: `i * 2` vs `2 * i` mismatch in proofs
- **Symptom**: `add_int_range` (deps) uses `2 * i + 1`, while symexec-generated VCs use `i * 2 + 1`. These are equal but not syntactically identical in Rocq.
- **Fix**: Used `replace ... with ... by (f_equal; lia)` to unify the forms in safety and entail proofs.

## Issue 4: `simpl` over-expanding `Z.of_nat (Z.to_nat i)`
- **Symptom**: `simpl` expanded `Z.of_nat (Z.to_nat i)` into a complex match expression, preventing `rewrite Hzi`.
- **Fix**: Used `change` to directly convert `sum_even_at_odd_upto_nat (S (Z.to_nat i)) lv` to its unfolded if-then-else form, then applied `rewrite Hzi`.

## Issue 5: `lia` cannot handle `Z.div`
- **Symptom**: `assert (Hi : Zlength lv / 2 = i) by lia` failed with "Cannot find witness".
- **Root cause**: `lia` treats `Z.div` as an opaque function.
- **Fix**: Added `Z.div_mod` and `Z.mod_pos_bound` hypotheses to expose the division relationship, then `lia` could derive the result.

## Issue 6: `entail_wit_1` auto-solved by `pre_process`
- **Symptom**: `pre_process` via `entailer!` automatically solved `entail_wit_1` (initialization VC), so subsequent `split_pure_spatial` failed with "No such goal".
- **Fix**: Used `pre_process. Qed.` for `entail_wit_1`.

## Reference examples consulted
- `QCP_examples/QCP_demos_LLM/sum.c` and `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — loop sum invariant patterns and tactic structure.

## Final state
- All 5 manual VCs proven with real proof work.
- `goal_check.v` compiles successfully.
- No `Admitted` or extra `Axiom` in `proof_manual.v`.
