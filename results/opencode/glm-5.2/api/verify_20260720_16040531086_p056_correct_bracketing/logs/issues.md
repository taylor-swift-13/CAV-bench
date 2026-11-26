# Issues Log

## Case: p056_correct_bracketing

### Issue 1: Missing loop invariant
- **Symptom**: C file had function contracts but no loop invariant for the `for` loop.
- **Root cause**: The annotation was incomplete.
- **Fix**: Added `Inv Assert` before the `for` loop with:
  - `level == angle_level_upto(i, l)` connecting C state to spec
  - `angle_nonnegative_prefix(i, l)` maintaining nonnegative prefix property
  - `0 <= level && level <= i` for overflow safety
  - Memory and preserved facts from precondition
- **Reference cases**: `QCP_demos_LLM/sum.c` (loop invariant patterns), `QCP_demos_LLM/chars.c` (CharArray patterns)

### Issue 2: entail_wit_1 spatial goal - `n |-> retval` vs `n |-> len`
- **Symptom**: `cancel (CharArray.full ...)` left an unsolved spatial goal `n |-> retval |-- n |-> len`.
- **Root cause**: `split_pure_spatial` separates pure facts from spatial goals, making `retval = len` unavailable in the spatial part.
- **Fix**: Added `try subst retval` before `split_pure_spatial` to substitute `retval` with `len` in the entire goal. Used `apply derivable1_refl` after `cancel` to close the remaining `n |-> len |-- n |-> len`.

### Issue 3: entail_wit_2_1 - `exfalso` on entailment goals
- **Symptom**: `exfalso` failed on entailment goals (`Unable to unify False with entailment`).
- **Root cause**: `exfalso` doesn't work directly on separation logic entailment goals.
- **Fix**: Used `assert (Hfalse : False) { ... }; destruct Hfalse` pattern instead.

### Issue 4: `Forall_nth` application
- **Symptom**: `apply Forall_nth in H12` failed (iff lemma not directly applicable).
- **Root cause**: `Forall_nth` is an `iff`, and `apply ... in` with iff requires explicit `proj1`.
- **Fix**: Used `apply (proj1 (Forall_nth (fun c : Z => c = 60 \/ c = 62) l) H12 (Z.to_nat i) 0)`.

### Issue 5: `split` overridden by `naive_C_Rules`
- **Symptom**: `split` failed on `/\` goals (`Unable to unify forall m : model, ... with ...`).
- **Root cause**: `Import naive_C_Rules` overrides the standard `split` tactic with a separation-logic-specific version.
- **Fix**: Used `apply conj` instead of `split` for `/\` (and `<->` after `unfold iff`) goals.

### Issue 6: `false = true` not `False`
- **Symptom**: `exact Hfalse` failed because `Hfalse : false = true` is not `False`.
- **Root cause**: `bool_of 0 = true` simplifies to `false = true`, which is a contradictory equality, not `False` itself.
- **Fix**: Used `discriminate Hfalse` for the `false = true -> P` direction, and `exfalso; lia` for the `P -> false = true` direction.

### Issue 7: `rewrite Hzi` direction
- **Symptom**: `rewrite Hzi` failed because the goal didn't contain `Znth i (app l (cons 0 nil)) 0`.
- **Root cause**: After `rewrite Hrec`, the goal had `Znth i l 0` (not `Znth i (app l (cons 0 nil)) 0`), so `rewrite Hzi` (which replaces `Znth i (app l (cons 0 nil)) 0` with `Znth i l 0`) found nothing.
- **Fix**: Used `rewrite Hzi in *` to rewrite in all hypotheses first, then `match goal with H : Znth i l 0 = 62 |- _ => rewrite H end` to use the rewritten hypothesis.

### Final state
- All 7 manual VCs proved with real proof work.
- No `Admitted` or extra `Axiom` in `proof_manual.v`.
- Full compilation chain (deps -> goal -> proof_auto -> proof_manual -> goal_check) succeeds.
