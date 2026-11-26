# Issues Log

## Case: p080_is_happy

### Issue 1: Missing loop invariant
- **Symptom**: symexec failed with "Lack of assertions in some paths for the loop" at line 59.
- **Root cause**: The for loop `for (i = 2; i < n; i++)` had no `Inv Assert` annotation.
- **Fix**: Added `Inv Assert` with `happy_prefix(i, l)`, `happy_adjacent(i, l)`, range constraints, and `CharArray::full` resource.

### Issue 2: Empty proof_manual.v not regenerated
- **Symptom**: symexec reported "manual proof file not updated. file open failed or file already exists."
- **Root cause**: Pre-existing empty proof_manual.v blocked regeneration.
- **Fix**: Deleted the empty file and re-ran symexec.

### Issue 3: string_bridge .vo conflict
- **Symptom**: coqc failed with "Required library string_bridge matches several files in path."
- **Root cause**: Another workspace's deps/string_bridge.vo was visible via -R examples SimpleC.EE.
- **Fix**: Removed own string_bridge.vo/.glob and recompiled; coqc used the other workspace's compatible .vo.

### Issue 4: proof_manual compilation - spatial goal not closed
- **Symptom**: `cancel (CharArray.full ...)` left store cell `n |-> len` uncanceled.
- **Fix**: Added `cancel (&("n") # Int |-> len)` for entail_wit_1.

### Issue 5: hypothesis pattern matching failures
- **Symptom**: `match goal with H : Znth _ (app l (cons 0 nil)) _ ...` failed to match.
- **Root cause**: `rewrite ... in *` approach didn't properly rewrite hypotheses; also `app l (cons 0 nil)` vs `l ++ (0 :: nil)` notation issues.
- **Fix**: Used `rewrite <- HZ` approach to rewrite the GOAL backwards to match hypothesis form, plus `replace` for arithmetic simplification (`i-2+2` → `i`, etc.).

### Issue 6: Arithmetic not simplified in goals
- **Symptom**: Terms like `i + 2 - 1`, `i - 2 + 2`, `0 + 1` not simplified automatically.
- **Fix**: Added `replace ... with ... by lia` before rewrites.

### Issue 7: Wrong disjunct selection in return witnesses
- **Symptom**: `right. right.` selected wrong disjunct for return_wit_2.
- **Fix**: return_wit_2 uses `right. left.` (disjunct 2: Znth j = Znth (j+2)), return_wit_3 uses `right. right.` (disjunct 3: Znth (j+1) = Znth (j+2)).

### Final Status
All 7 manual proof obligations discharged. goal_check.v compiles. No Admitted or Axiom in proof_manual.v.
