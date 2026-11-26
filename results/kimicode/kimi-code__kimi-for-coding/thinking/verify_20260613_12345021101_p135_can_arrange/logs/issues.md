# p135_can_arrange Verification Issues

## Issue 1: Missing loop invariant caused symexec failure
- **Symptom**: `linux-binary/symexec` failed with `Error: Lack of assertions in some paths for the loop! in ...p135_can_arrange.c:35:4`.
- **Root cause**: The `for` loop at line 35 had no `Inv Assert`, so QCP could not establish a loop invariant.
- **Fix**: Added an `Inv Assert` before the loop that preserves:
  - variable ranges (`0 <= i <= arr_size@pre`);
  - `@pre` bridges for `arr`, `arr_size`;
  - the spec predicate `can_arrange_prefix(i, input_l, max)`;
  - the array resource `IntArray::full(arr, arr_size, input_l)`.

## Issue 2: proof_manual.v had missing manual witness proofs
- **Symptom**: After symexec, `p135_can_arrange_goal_check.v` failed because `proof_of_p135_can_arrange_entail_wit_1` was missing from `p135_can_arrange_proof_manual.v`.
- **Root cause**: The generated `proof_auto.v` only contained auto-proof obligations; the four entail/return witnesses (`entail_wit_1`, `entail_wit_2_1`, `entail_wit_2_2`, `return_wit_1`) required manual proofs.
- **Fix**: Implemented the four lemmas in `p135_can_arrange_proof_manual.v` using `pre_process`, `coq_prop_andp_right`, spatial cancellation, and pure reasoning over `can_arrange_prefix` / `problem_135_spec`.

## Issue 3: Proving the return witness required careful handling of the `max = -1` vs `max >= 0` cases
- **Symptom**: Initial attempts at `proof_of_p135_can_arrange_return_wit_1` left unsolved goals or hit `lia` witness failures.
- **Root cause**: The connection between `can_arrange_prefix` (which states `max = -1 \/ can_arrange_hit`) and `problem_135_spec` must explicitly use the prefix invariant's universal clause and the fact that `i = arr_size_pre` at loop exit.
- **Fix**: Derived `i = arr_size_pre`, destructed the `can_arrange_prefix` disjunction, and in each branch built the matching disjunct of `problem_135_spec`, instantiating the existential with `max` and using `specialize` on the prefix invariant's universal property.

## Final Result
`run_audit.sh` completed successfully with `[audit] SUCCESS`.
