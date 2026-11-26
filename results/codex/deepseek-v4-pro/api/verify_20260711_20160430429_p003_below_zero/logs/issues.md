# Issues: p003_below_zero

## Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop"
- **Location**: `verify_20260711_20160430429_p003_below_zero.c:23` (for loop)
- **Root cause**: The for loop lacked an `Inv Assert` annotation
- **Fix**: Added loop invariant expressing:
  - `operations == operations@pre && operations_size == operations_size@pre`
  - `0 <= i && i <= operations_size`
  - All prefix sums within INT_MIN..INT_MAX range
  - `num == sum(sublist(0, i, l))` (running sum)
  - `forall k < i, 0 <= sum(sublist(0, k+1, l))` (no negative prefix so far)
  - `IntArray::full(operations, operations_size, l)`

## Issue 2: Manual proof for 5 witnesses
- **Symptom**: symexec generated proof_manual.v with 5 Admitted witnesses
- **Witnesses**: safety_wit_3, entail_wit_1, entail_wit_2, return_wit_1, return_wit_2
- **Fix**: Proved all 5 witnesses using:
  - `sublist_split` and `sublist_single` for sublist decomposition
  - `sum_app` for sum of concatenation
  - `IntArray.full_Zlength` for length relationship
  - `lia` for arithmetic reasoning
  - `split` / `repeat split` for model-level conjunction decomposition
