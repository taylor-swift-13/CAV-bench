# Issues Log

## Case: p080_is_happy

### Issue 1: Missing loop invariant
- **Symptom**: The original C file had no `Inv Assert` for the `for (i = 2; i < n; i++)` loop.
- **Root cause**: The annotation was incomplete; the loop invariant was not provided.
- **Fix**: Added `Inv Assert` before the loop with:
  - Variable bindings: `s == s@pre`, `n == len`, `Zlength(l) == len`
  - Range constraints: `0 <= len`, `len < INT_MAX`, `3 <= n`, `2 <= i`, `i <= n`
  - Logical properties: `ascii_range(l)`, `happy_prefix(i, l)`, `happy_adjacent(i, l)`, non-zero chars
  - Memory: `CharArray::full(s, len + 1, app(l, cons(0, nil)))`
- **Symexec**: Succeeded on first run after adding the invariant.

### Issue 2: Manual VC proofs (7 total)
- **Symptom**: 7 manual VCs generated: 2 entailment (loop init, loop step) + 5 return (loop exit return 1, in-loop returns 0, early returns 0).
- **Key challenges**:
  - Converting `Znth k (app l (cons 0 nil)) 0` to `Znth k l 0` using `app_Znth1` lemma (requires `0 <= k < Zlength l`).
  - Arithmetic simplification: `i - 2 + 2` not auto-simplified to `i`, `0 + 1` not auto-simplified to `1` after `exists`.
  - `cancel (pattern)` only cancels one resource; needed `cancel; cancel.` for entail_wit_1 (which has a store cell `&("n") |-> retval` alongside the array).
  - `subst retval` needed to unify store cell values (`retval = len`) before spatial cancel.
  - `happy_prefix` takes a conjunction `2 <= k < i` (not two separate args) for specialization.
  - `match goal` hypothesis `H` only available within match body.
- **Resolution**: All 7 VCs proved with real proof work using `pre_process`, `split_pure_spatial`, `cancel`, `split_pures`, `dump_pre_spatial`, `app_Znth1`, `lia`, and `problem_80_spec` case analysis.

### Issue 3: return_wit_4 arithmetic
- **Symptom**: `rewrite <- (app_Znth1 ... 1)` failed because `0 + 1` was not simplified to `1` in the goal after `exists 0`.
- **Fix**: Added `replace (0 + 1) with 1 by lia` before the rewrite.

### Final compilation
All 6 Coq files compile in dependency order:
1. `deps/string_bridge.v` ✓
2. `deps/p080_is_happy.v` ✓
3. `p080_is_happy_goal.v` ✓
4. `p080_is_happy_proof_auto.v` ✓
5. `p080_is_happy_proof_manual.v` ✓ (no Admitted, no extra Axiom)
6. `p080_is_happy_goal_check.v` ✓
