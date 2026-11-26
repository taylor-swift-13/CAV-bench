# Issues Log — p109_move_one_ball

## Case
- Input C: `QCP_examples/CAV/verify_20260720_23080417914_p109_move_one_ball/verify_20260720_23080417914_p109_move_one_ball.c`
- Target function: `p109_move_one_ball`
- Proof type: direct proof

## Issue 1: Missing loop invariant and assertions
- **Symptom**: The original C file had no `Inv Assert` for the `for` loop and no intermediate `Assert` statements.
- **Root cause**: Annotation was incomplete; symexec needed a loop invariant connecting `num` to `count_descents_prefix(i, input_l)`.
- **Fix**: Added `Inv Assert` with `num == count_descents_prefix(i, input_l)`, variable bounds, and `IntArray::full` resource.

## Issue 2: symexec "Cannot derive the condition of Memory Read" at `arr[arr_size - 1]`
- **Symptom**: After adding intermediate `Assert` statements, symexec failed at the wrap-around array read `arr[arr_size - 1]` with "Cannot derive the condition of Memory Read".
- **Root cause**: The `Assert` after the loop cut the symbolic state and did not carry `1 <= arr_size`, so symexec could not derive `0 <= arr_size - 1` for the array index.
- **Fix**: Initially added `1 <= arr_size && arr_size < INT_MAX` to the Assert. But this led to Issue 3. Ultimately removed all intermediate Asserts and relied on the loop invariant alone, which preserves the full symbolic state through to the return.

## Issue 3: symexec "Fail to Remove Memory Permission of i" at return
- **Symptom**: With intermediate Asserts in place, symexec failed at `return 1` with "Fail to Remove Memory Permission of i:338".
- **Root cause**: The `Assert` statements cut the symbolic state, losing track of the local variable `i`'s memory cell, which prevented symexec from reclaiming it at function return.
- **Fix**: Removed all intermediate `Assert` statements. The loop invariant alone is sufficient — symexec tracks the full state through the wrap-around check and return without any state cuts.

## Issue 4: proof_manual.v — `lia` cannot substitute inside opaque `Znth`
- **Symptom**: In safety_wit_12 and return_wit proofs, `lia` failed with "Cannot find witness" when trying to relate `Znth(arr_size_pre - 1, input_l)` to `Znth(Zlength(input_l) - 1, input_l)`.
- **Root cause**: `lia` treats `Znth` as an opaque function, so even though `arr_size_pre = Zlength(input_l)`, it cannot substitute inside `Znth(arr_size_pre - 1, ...)`.
- **Fix**: Added explicit `assert (Hi : i = arr_size_pre) by lia` and `match goal with H : Znth (arr_size_pre - 1) ... => rewrite <- Hi in H end` to rewrite `arr_size_pre` to `i` in the hypothesis before calling `lia`.

## Issue 5: proof_manual.v — `rewrite <- Hilen` direction
- **Symptom**: `rewrite Hilen in Hc` failed with "Found no subterm matching i in Hc".
- **Root cause**: `Hilen : i = Zlength input_l`. `rewrite Hilen` replaces `i` with `Zlength input_l`, but `Hc` (after `unfold cyclic_descents`) contains `Zlength input_l`, not `i`. Need the reverse direction.
- **Fix**: Changed to `rewrite <- Hilen in Hc` to replace `Zlength input_l` with `i`.

## Issue 6: proof_manual.v — `destruct` without `eqn:` loses hypothesis name
- **Symptom**: `apply Z.ltb_ge in e` failed with "No such hypothesis: e".
- **Root cause**: `destruct (Z.ltb ...)` without `eqn:` does not create a named hypothesis for the equation.
- **Fix**: Added `eqn:Heq` to all `destruct (Z.ltb ...)` calls and changed references from `e` to `Heq`.

## Issue 7: proof_manual.v — `Z2Nat.id` rewrite on nat hypothesis
- **Symptom**: `rewrite <- Z2Nat.id in Hm` failed with "Nothing to rewrite in Hm".
- **Root cause**: `Z2Nat.id` operates on `Z` terms (`Z.of_nat (Z.to_nat n) = n`), but `Hm : Z.to_nat i = O` is about `nat` terms.
- **Fix**: Used `assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia)` then `rewrite Hm in Hzi` to derive the needed equality.

## Issue 8: proof_manual.v — connecting `count_descents_prefix_nat (S m)` to `num`
- **Symptom**: `unfold count_descents_prefix. rewrite Hm.` failed with "Found no subterm matching Z.to_nat i".
- **Root cause**: After unfolding and rewriting, the goal had `count_descents_prefix_nat (S m) input_l`, not `count_descents_prefix_nat (Z.to_nat i) input_l`.
- **Fix**: Used `replace (count_descents_prefix_nat (S m) input_l) with (count_descents_prefix i input_l)` with a side-proof `unfold count_descents_prefix; rewrite Hm; reflexivity`.

## Reference examples used
- `QCP_examples/QCP_demos_LLM/sum.c` — loop invariant pattern for array counting
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — loop invariant with existential
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — proof tactic patterns (`pre_process`, `split_pure_spatial`, `cancel`, `dump_pre_spatial`, `lia`)

## Final state
- All 9 manual VCs proved with real proofs (no Admitted, no Axiom).
- Full compilation sequence: deps → goal → proof_auto → proof_manual → goal_check — all pass.
- proof_manual.v contains only witness theorem proofs.
