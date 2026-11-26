# Verification Issues: p052_below_threshold

## Resolved Issues

1. **Missing loop invariant**
   - Symexec failed because the original function contract did not provide a loop invariant.
   - Resolution: added an `Inv Assert` that records the scan progress, the bound on all already-scanned elements, and preservation of the array resource.

2. **`cancel` failure on disjunctive postcondition in `return_wit_1`**
   - `cancel` could not unify the spatial goal because the postcondition is an `||` of nested `&&`s mixing pure and spatial parts.
   - Resolution: used `derivable1_trans` to target the true branch as an intermediate assertion, then built the pure parts with `coq_prop_andp_right` and dispatched the spatial part with `cancel`.

3. **`Z.compare_lt_iff`/`Z.compare_gt_iff` for entail witness**
   - Direct `Z.compare` / `Z.lt_compare` lemmas did not match the goal produced by symbolic execution.
   - Resolution: used `Z.compare_lt_iff` / `Z.compare_gt_iff` and `lia` to connect the C comparison with the integer ordering.

## Outstanding Issues

None. `run_audit.sh` completes successfully.
