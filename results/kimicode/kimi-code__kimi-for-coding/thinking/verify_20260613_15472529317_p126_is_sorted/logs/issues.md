# p126_is_sorted Verification Issues

## Issue 1: Missing loop invariant caused symexec failure

- **Location**: `QCP_examples/CAV/verify_20260613_15472529317_p126_is_sorted/verify_20260613_15472529317_p126_is_sorted.c:40`
- **Symptom**: `linux-binary/symexec` failed with:
  ```
  fatal error: Error: Lack of assertions in some paths for the loop!
  ```
- **Root cause**: The `for` loop iterating over the array had no `Inv Assert`. Symbolic execution requires an explicit loop invariant to generate VC for the verification condition.
- **Fix**: Added a predicate-first loop invariant:
  ```c
  /*@ Inv Assert
      lst == lst@pre &&
      lst_size == lst_size@pre &&
      lst_size == Zlength(lv) &&
      1 <= i && i <= lst_size &&
      sorted_no_triple_prefix(i, lv) &&
      IntArray::full(lst, lst_size, lv)
  */
  ```
  The invariant keeps the array resource, bounds on `i`, and the mathematical property that the processed prefix `lv[0..i-1]` is sorted and contains no triple duplicates.

## Issue 2: Proving manual VC for false-return paths

- **Location**: `SeparationLogic/examples/CAV/verify_20260613_15472529317_p126_is_sorted/p126_is_sorted_proof_manual.v`
- **Symptom**: After symexec, `return_wit_2` and `return_wit_3` required showing `problem_126_spec(lv, false)` when the loop discovers an out-of-order pair or a triple duplicate.
- **Root cause**: The function contract only guarantees the final boolean result via `problem_126_spec`. When returning early, the proof must derive that the full list does not satisfy `sorted_no_triple_prefix` from the local violation.
- **Fix**: Inlined the proof: unfold `problem_126_spec` and `sorted_no_triple_prefix`, then specialize the universal quantifier to the index `i` where the violation occurs, using the facts that `i < Zlength lv`.

## Final Result: Success
