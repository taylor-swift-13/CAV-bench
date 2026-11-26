# Issues Log: p152_compare

## Summary
Verification completed successfully. The case required adding a loop invariant to the C annotation and proving seven manual VCs in `p152_compare_proof_manual.v`. Helper lemmas about `compare_list` / `compare_prefix_list` were added to `deps/p152_compare.v` (the case's `common_case_formal_lib`).

## Issues Encountered

### 1. Missing loop invariant caused symexec failure
**Symptom:**
```
fatal error: Error: Lack of assertions in some paths for the loop! in ...p152_compare.c:82:4
```
**Root cause:** The `for (i=0;i<n;i++)` loop in `p152_compare` had no `Inv Assert`.
**Resolution:** Added a predicate-first loop invariant expressing the already-written output prefix, the uninitialized suffix, input-array preservation, and the needed `compare_int_range` fact for the `abs` call. The annotation-subagent validated the invariant on a scratch copy before main integrated it.

### 2. Empty `p152_compare_proof_manual.v` after first symexec
**Symptom:** After the initial successful symexec, `p152_compare_proof_manual.v` was 0 bytes and `goal_check` failed with:
```
The field proof_of_abs_return_wit_1 is missing in ...VC_Correctness.
```
**Root cause:** The manual-proof file existed as an empty placeholder before symexec, so symexec did not write the skeleton.
**Resolution:** Deleted the empty `p152_compare_proof_manual.v` and reran symexec, which emitted the required `Admitted` skeleton.

### 3. `vc-proving-subagent` timed out
**Symptom:** The delegated `vc-proving-subagent` did not return within 1800 s.
**Root cause:** The subagent spent the budget searching for the right separation-logic / list lemmas and its scratch manual did not compile by timeout.
**Resolution:** Main agent took over, fixed the proofs directly, and integrated the necessary helper lemmas into `deps/p152_compare.v`. The final manual compiles and `goal_check.v` passes.

### 4. Tactic environment sensitivity
**Symptom:** `dump_pre_spatial` appeared to stop working after adding `Coq.micromega.Psatz`.
**Root cause:** `Require Import Psatz` (and importing `Lia` in some positions) interacts with notation/scopes in a way that prevents `dump_pre_spatial` from matching `P |-- “ Q ”`.
**Resolution:** Removed `Coq.micromega.Psatz` from `p152_compare_proof_manual.v` and used `Require Import Lia.` for integer arithmetic. Proved pure arithmetic goals with `specialize` / `lia` after `dump_pre_spatial`.

### 5. Spatial full-array combination
**Symptom:** After reducing the return witness to `seg ** undef_seg |-- full`, `entailer!` alone did not close the goal.
**Root cause:** `IntArray.seg_to_full` introduces `full (data_2 + 0 * sizeof(INT)) (Zlength game_l - 0) ...` and the empty `undef_seg` needs explicit elimination.
**Resolution:** Used `simpl`, `replace ... with ... by lia`, `rewrite IntArray.undef_seg_empty`, then `entailer!`.

## Final State
- `verify_20260627_17310914415_p152_compare.c` annotated and symexec succeeds.
- `deps/p152_compare.v` compiles and contains the original spec plus helper lemmas.
- `p152_compare_goal.v`, `p152_compare_proof_auto.v`, `p152_compare_proof_manual.v`, `p152_compare_goal_check.v` all compile in dependency order.
- No `Admitted` or extra `Axiom` remains in manual proof or spec file.

Final Result: Success
