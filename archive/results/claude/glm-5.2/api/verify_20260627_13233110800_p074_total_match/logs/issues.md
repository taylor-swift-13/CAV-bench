# Issues Log

## Issue 1: Missing loop annotations for CharPtrArray2 + strlen

**Symptom**: symexec failed with "Cannot derive the precondition of function strlen"
**Location**: `p074_total_match.c`, both `for` loops
**Root cause**: The C file had function-level `Require`/`Ensure` contracts but no loop invariants (`Inv Assert`) or assertions (`Assert`) to split `CharPtrArray2::full` into per-element resources for `strlen` calls.
**Fix**: Added `Inv Assert` with `total_prefix_state_74` tracking, `Assert` with `CharPtrArray2::missing_i` + `data_at` + `store_string` for array element access, and `where` clauses on `strlen` calls to bind `str = row_payload_z_74(Znth(i, rows, nil))`. Pattern follows `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c` reference and `string.strategies` for `store_string` ↔ `CharArray::full` conversion.

## Issue 2: Sibling workspace .vo file conflict

**Symptom**: `coqc` error "Required library p074_total_match matches several files in path"
**Location**: Compilation of `p074_total_match_goal.v`
**Root cause**: Stale `.vo`/`.glob` artifacts from sibling workspace `verify_20260623_dlc_p074_total_match` conflicted with bare-name `Require Import p074_total_match`.
**Fix**: Removed stale `.vo`/`.glob` build artifacts from sibling workspace deps directory.

## Issue 3: Proof tactics for separation logic VCs

**Symptom**: Multiple proof failures during `proof_manual.v` compilation
**Issues and fixes**:
1. `row_len_z_74` definition not unfolded by `reflexivity` → used `unfold row_len_z_74; exact PreH1`
2. `entailer!` fails on spatial identity goals → used `cancel` tactic instead
3. `split_pure_spatial` puts spatial goal first, pure second → swapped bullet order
4. `dump_pre_spatial` fails on pure conjunction → added `split_pures` before `dump_pre_spatial`
5. `rows_well_formed_74` destruct nesting wrong for `0 <= n <= 100` notation → used `[_ [[_ _] [[Htot _] _]]]` pattern
6. `full_split_to_missing_i` argument order is `(p, i, n, rows)` not `(p, n, i, rows)`
7. `entailer!` doesn't auto-convert `CharArray::full` to `store_string` → used `rewrite Hlen; rewrite Hrow at 2` before `entailer!`
8. `rewrite Hrow` causes recursive expansion inside `row_payload_z_74(...)` → used `rewrite <- Hlen; rewrite <- Hrow` in goal for merge proofs
9. `match goal with` pattern `?i >= ?n` doesn't match due to `Z.ge` unfolding → used explicit destruct + `total_prefix_state_74_full`
10. `sizeof_ptr` rewrite needed in goal, not in `Hmerge` (unfold already replaced it with `4`)
11. `0 <= retval` goal needed `row_len_z_74_nonneg` lemma, not `total_prefix_state_74_nonneg`

## Reference examples used
- `QCP_examples/QCP_demos_LLM/2DCharPtrArray.c` — CharPtrArray2 split pattern
- `SeparationLogic/examples/QCP_demos_LLM/two_d_char_ptr_array_proof_manual.v` — proof tactics
- `SeparationLogic/examples/QCP_demos_LLM/ptr_array2_strategy_proof.v` — split/merge lemma usage
- `QCP_examples/stdlib/string.strategies` — store_string ↔ CharArray::full conversion
