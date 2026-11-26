# Issues Log — p052_below_threshold

## Case Summary
- **Target function**: `p052_below_threshold`
- **Input C**: `verify_20260623_05563930975_p052_below_threshold.c`
- **Contract**: Checks if all elements in array `l` are below threshold `t`; returns 1 if all below, 0 otherwise.

## Issue 1: Missing loop invariant (symexec failure)
- **Symptom**: symexec failed with `Lack of assertions in some paths for the loop!` at line 31 (the `for` loop).
- **Root cause**: The original C file had no `Inv Assert` for the loop.
- **Fix**: Added loop invariant expressing:
  - Variable range: `0 <= i && i <= l_size`
  - `@pre` bridges: `l == l@pre && l_size == l_size@pre && t == t@pre`
  - Integer safety: `0 <= l_size && l_size < INT_MAX && l_size == Zlength(input_l)`
  - Core logical property: `forall (k: Z), 0 <= k && k < i => input_l[k] < t` (all processed elements are below threshold)
  - Memory resource: `IntArray::full(l, l_size, input_l)`
- **Result**: symexec succeeded, generating 4 manual proof obligations.

## Issue 2: Rewrite direction errors in proof_manual.v
- **Symptom**: Two compilation errors in `return_wit_1` proof due to wrong rewrite direction.
- **Root cause**: Used `rewrite <- Hlen in Hi` (replaces `Zlength input_l` with `l_size_pre`) when I needed `rewrite Hlen in Hi` (replaces `l_size_pre` with `Zlength input_l`). Similarly, used `rewrite <- Hi` when `rewrite Hi` was needed.
- **Fix**: Corrected both rewrite directions. `Hi : i = Zlength input_l` after rewrite, then `rewrite Hi` transforms goal `j < i` into `j < Zlength input_l` which matches hypothesis `Hj2`.
- **Result**: All 4 manual proofs compiled successfully.

## Manual Proof Obligations
1. **entail_wit_1** (loop init): Proved vacuous forall (k < 0), derived Zlength from IntArray.full via `prop_apply IntArray.full_Zlength`.
2. **entail_wit_2** (loop step): Extended forall from `k < i` to `k < i+1` by case split on `k < i` vs `k = i`.
3. **return_wit_1** (return 1): All elements below threshold → `problem_52_spec(input_l, t, true)`. Used `i = l_size = Zlength(input_l)` to connect invariant forall to spec.
4. **return_wit_2** (return 0): Found element >= t → `problem_52_spec(input_l, t, false)`. Used counterexample at index `i` to negate the universal quantifier.

## Reference Examples Used
- `QCP_examples/QCP_demos_LLM/sum.c` — array loop invariant pattern with `IntArray::full`, `@pre` bridges, and forall over processed prefix.
- `QCP_examples/QCP_demos_LLM/array_cases.c` — array loop patterns with `forall (k: Z)` invariants.
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — proof tactics: `pre_process`, `prop_apply IntArray.full_Zlength`, `split_pure_spatial`, `cancel`, `split_pures`, `dump_pre_spatial`.

## Final Status
- All 5 compilation steps (deps → goal → proof_auto → proof_manual → goal_check) succeeded.
- No `Admitted` or extra `Axiom` in `proof_manual.v`.
- Original executable C and function contract preserved.
