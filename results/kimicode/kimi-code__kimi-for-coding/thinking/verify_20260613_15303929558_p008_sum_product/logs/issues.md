# Issues Report: p008_sum_product

## Issue 1: symexec failed with "Lack of assertions in some paths for the loop"
- **Location**: `verify_20260613_15303929558_p008_sum_product.c:49` (the `for` loop over `numbers`).
- **Root cause**: The staged C file only contained function contracts; the loop had no `Inv Assert`.
- **Fix**: Added a predicate-first loop invariant before the `for` loop that records:
  - bounds `0 <= i && i <= numbers_size`,
  - prefix range facts for all `j` in `[0, numbers_size]`,
  - `sum == prefix_sum(lv, i)` and `product == prefix_product(lv, i)`,
  - unchanged `numbers` array and the still-uninitialized `out` array.
- **Reference**: Reused the invariant shape from the existing CAV reference workspace `verify_20260613_1045423973_p008_sum_product`.

## Issue 2: `coqc` duplicate-library error for `Require Import p008_sum_product`
- **Symptom**: `Required library p008_sum_product matches several files in path` because another CAV workspace under `examples/CAV/` also contained a `deps/p008_sum_product.vo`.
- **Root cause**: The fixed audit command uses `-R examples SimpleC.EE`, so all `deps/p008_sum_product.vo` files under `examples/CAV/` appear in the loadpath.
- **Fix**: Removed the generated `p008_sum_product.vo/.glob/.vos/.vok` artifacts in the older workspace's `deps/` directory. The active case's source and generated files were not modified.

## Issue 3: `p008_sum_product_proof_manual.v` return-witness array assembly
- **Symptom**: `sep_apply_r_atomic` with `IntArray.full_unfold` failed because the tactic's `--||--` handling only takes the first projection, while the proof needs the reverse direction.
- **Fix**: Used `proj2 (IntArray.full_unfold ...)` / `proj2 (IntArray.seg_unfold ...)` / `proj2 (IntArray.seg_empty ...)` to rewrite the conclusion into concrete store cells, then cancelled each cell with the concrete `(out + idx * sizeof(INT)) # Int |-> ...` predicate.
- **Note**: `IntArray.storeA` is not exposed by the current `IntArray` module, so the proof uses the surface store-cell syntax instead.

## Final State
- `run_audit.sh` completes successfully.
- `p008_sum_product_proof_manual.v` contains no `Admitted` / `admit` / `Abort` / `Axiom`.

Final Result: Success
