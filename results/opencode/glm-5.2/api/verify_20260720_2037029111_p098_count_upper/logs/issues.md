# Issues Log

## Case: p098_count_upper

### Issue 1: Missing loop invariant
- **Symptom**: The C file had no `Inv Assert` for the `for` loop in `p098_count_upper`.
- **Root cause**: The initial C annotation only had function-level `Require`/`Ensure` but no loop invariant.
- **Fix**: Added `Inv Assert` with `count == count_upper_even_upto(i, l)` plus range, memory, and pure facts.

### Issue 2: Annotation syntax error
- **Symptom**: symexec parse error at `count_upper_even_upto i l` — "unexpected PT_IDENT, expecting PT_STARSLASH".
- **Root cause**: Used ML-style function application `f a b` instead of QCP syntax `f(a, b)`.
- **Fix**: Changed to `count_upper_even_upto(i, l)`.

### Issue 3: Empty proof_manual.v on first symexec run
- **Symptom**: First symexec run produced a 0-byte `proof_manual.v`.
- **Root cause**: An empty file was left from a prior failed parse attempt; symexec did not overwrite it.
- **Fix**: Deleted the empty file and re-ran symexec.

### Issue 4: Helper lemmas needed for manual proofs
- **Symptom**: Manual witnesses required mathematical facts about `count_upper_even_upto` and `count_upper_even_from` that were not in the deps.
- **Root cause**: The deps file (`p098_count_upper.v`) only has definitions, no lemmas.
- **Fix**: Created `p098_count_upper_lib.v` with helper lemmas (step property, bound, equivalence, Znth properties). Added `/*@ Import Coq Require Import SimpleC.EE.CAV.verify_20260720_2037029111_p098_count_upper.p098_count_upper_lib */` to the C file and re-ran symexec.

### Issue 5: `simpl` tactic changing expression structure
- **Symptom**: In the lib proofs, `simpl` changed `idx + 1` to `Z.succ idx` and `andb` to `if-then-else`, causing `rewrite` patterns to fail.
- **Root cause**: `simpl` aggressively normalizes Z arithmetic and boolean expressions.
- **Fix**: Used `change` for definitional replacements, `cbn [count_upper_even_upto_nat]` for targeted simplification, and explicit `assert`/`rewrite` chains instead of relying on `simpl`.

### Issue 6: `Znth_app_cons0` application direction
- **Symptom**: `apply Znth_app_cons0` failed to prove `Znth i l 0 = 85` directly.
- **Root cause**: `Znth_app_cons0` proves `Znth i (app l [0]) 0 = Znth i l 0`, not the other direction.
- **Fix**: Used `assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply Znth_app_cons0; lia)` then `rewrite Happ in H` to convert the precondition.

### Issue 7: `retval` vs `len` in spatial resources (entail_wit_1)
- **Symptom**: `cancel (&("n") # Int |-> retval)` failed because the post had `len` not `retval`.
- **Root cause**: The `strlen` call returns `retval` which equals `len`, but `cancel` matches syntactically.
- **Fix**: Added `subst retval` before `split_pure_spatial`.

### Final result
All 14 manual witnesses proven. All files compile in dependency order. No `Admitted` or extra `Axiom` in proof_manual.v or lib.
