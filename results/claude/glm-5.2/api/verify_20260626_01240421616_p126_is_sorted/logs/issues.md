# Issues Log — p126_is_sorted

## Case Summary

**Input C**: `p126_is_sorted.c` — checks whether a list of non-negative integers is sorted in ascending order with no triple of consecutive equal elements.

**Target function**: `p126_is_sorted`

**Contract**: `problem_126_spec(lv, b)` defined as `sorted_no_triple_prefix (Zlength lv) lv <-> b = true`, where `sorted_no_triple_prefix i l` captures (1) sorted ascending on prefix [0,i) and (2) no three consecutive equal elements on prefix [0,i).

## Issue 1: Missing loop invariant

**Symptom**: symexec failed with `Error: Lack of assertions in some paths for the loop!` on the `for` loop at line 39.

**Root cause**: The C file had the function-level `Require`/`Ensure` contract but no `Inv Assert` for the `for` loop.

**Fix**: Added a loop invariant expressing that the prefix [0, i) of the list satisfies `sorted_no_triple_prefix(i, lv)`, plus range facts (`1 <= i <= lst_size`, `lst_size == Zlength(lv)`, `problem_126_pre(lv)`), `@pre` bridges (`lst == lst@pre`, `lst_size == lst_size@pre`), and the spatial resource `IntArray::full(lst, lst_size, lv)`.

**Reference examples consulted**: `QCP_examples/QCP_demos_LLM/majorityElement.c` (annotation syntax, `@pre` bridge pattern, `Inv Assert` structure).

## Issue 2: proof_manual.v initially not regenerated

**Symptom**: After first symexec run, `p126_is_sorted_proof_manual.v` remained empty (0 lines) with warning `manual proof file not updated. file open failed or file already exists.`

**Root cause**: The runner had staged an empty proof_manual.v; symexec did not overwrite it.

**Fix**: Deleted the empty file and re-ran symexec, which generated 7 manual proof obligations.

## Issue 3: Bullet nesting in proof_manual.v

**Symptom**: Compilation error `Wrong bullet -: Current bullet - is not finished.`

**Root cause**: Inner `split.` subgoals used `-` bullets, same level as `split_pure_spatial` bullets.

**Fix**: Changed inner bullets to `+` (for `split.`) and `*` (for `destruct`), matching the convention in `majorityElement_proof_manual.v`.

## Issue 4: Missing `exfalso` in return witnesses

**Symptom**: `Unable to unify "~ (...)" with "false = true"` in return_wit_2.

**Root cause**: After `unfold problem_126_spec; split`, the forward direction goal is `sorted_no_triple_prefix (Zlength lv) lv -> false = true`. Tried to `apply Hnotriple` directly to goal `false = true` instead of converting to `False` first.

**Fix**: Added `exfalso` before applying the negation hypothesis, changing the goal from `false = true` to `False`.

## Final Resolution

All 7 manual proof obligations discharged with real proofs:
- `entail_wit_1`: Loop invariant initialization — `sorted_no_triple_prefix 1 lv` vacuously true.
- `entail_wit_2_1`: Loop step (i >= 2, not triple because Znth i ≠ Znth (i-1)) — extends sorted_no_triple_prefix from i to i+1.
- `entail_wit_2_2`: Loop step (i < 2) — extends from i=1 to i+1=2, triple part vacuous.
- `entail_wit_2_3`: Loop step (i >= 2, not triple because Znth i ≠ Znth (i-2)) — extends sorted_no_triple_prefix.
- `return_wit_1`: Return 1 (loop exits) — i = Zlength(lv), so sorted_no_triple_prefix holds for full list.
- `return_wit_2`: Return 0 (triple found) — triple at index i contradicts sorted_no_triple_prefix for full list.
- `return_wit_3`: Return 0 (unsorted) — inversion at index i contradicts sorted_no_triple_prefix for full list.

No Admitted, Axiom, or helper definitions in proof_manual.v.
