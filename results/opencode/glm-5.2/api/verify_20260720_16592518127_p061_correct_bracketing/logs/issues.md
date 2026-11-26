# Issues Log - p061_correct_bracketing

## Case
- Input C: `p061_correct_bracketing.c`
- Target function: `p061_correct_bracketing`
- Workspace: `verify_20260720_16592518127_p061_correct_bracketing`

## Issues Encountered

### 1. Missing loop invariant (symexec failure)
- **Symptom**: `fatal error: Lack of assertions in some paths for the loop!` at line 56:4
- **Root cause**: The `for` loop had no `Inv Assert` annotation.
- **Fix**: Added `Inv Assert` before the `for` loop capturing:
  - Loop counter bounds: `0 <= i && i <= n`
  - Level tracking: `level == paren_level_upto(i, l)`
  - Non-negative prefix invariant: `paren_nonnegative_prefix(i, l)`
  - Problem preconditions and memory shape preserved
- Also added an `Assert` after the if-else block to connect `level` to `paren_level_upto(i+1, l)` for the early-return VC.

### 2. Annotation syntax error (curried application)
- **Symptom**: `bison: syntax error, unexpected PT_IDENT` at `paren_level_upto i l`
- **Root cause**: QCP annotation syntax requires comma-separated arguments in parentheses for multi-argument functions: `paren_level_upto(i, l)`, not curried `paren_level_upto i l`.
- **Fix**: Changed all multi-argument function calls to use `(arg1, arg2, ...)` syntax.

### 3. `level <= len` invariant requires bound lemma
- **Symptom**: Including `level <= len` in the invariant caused `safety_wit_4` to be auto-provable, but `entail_wit_3` (preservation) required proving `paren_level_upto(i+1, l) <= len`, which needs an inductive bound lemma.
- **Fix**: Removed `level <= len` from the invariant. This moved the overflow safety check (`safety_wit_4`) to manual, but made `entail_wit_3` provable. Proved `safety_wit_4` by establishing `paren_level_upto i l <= i` via inline induction on `paren_level_upto_nat`.

### 4. Missing `paren_nonnegative_prefix(i, l)` in Assert
- **Symptom**: `entail_wit_3` (preservation VC) could not prove `paren_nonnegative_prefix(i+1, l)` because `paren_nonnegative_prefix(i, l)` was not in the hypothesis.
- **Root cause**: The `Assert` annotation didn't include `paren_nonnegative_prefix(i, l)`.
- **Fix**: Added `paren_nonnegative_prefix(i, l)` to the Assert annotation.

### 5. Spatial-pure entailment (`Q |-- "P"`) not handled by `split_pure_spatial`
- **Symptom**: After `split_pure_spatial`, the spatial goal was `CharArray.full |-- (pure fact)` instead of `CharArray.full |-- CharArray.full`.
- **Root cause**: When the right side has `pure && CharArray.full` (connected with `&&`, not `**`), `split_pure_spatial` produces a spatial-pure entailment for the pure fact goals.
- **Fix**: Used `derivable1s_coq_prop_r` lemma (`forall P x, P -> x |-- "P"`) to convert spatial-pure entailments to pure goals via `apply derivable1s_coq_prop_r`.

### 6. `Znth i (app l (cons 0 nil)) 0` vs `Znth i l 0` connection
- **Symptom**: The VCs use `Znth i (app l (cons 0 nil)) 0` but `paren_level_upto` uses `Znth i l 0`.
- **Fix**: Used `app_Znth1` lemma to rewrite the hypothesis: `rewrite (Happ Hpre) in H`.

### 7. `tauto` failure on `iff` with `false`
- **Symptom**: `tauto` failed on `false = true <-> P` after `cbn`.
- **Root cause**: `cbn` didn't fully reduce `Z.eqb 0 1` to `false`.
- **Fix**: Used `assert (Hbf : Z.eqb 0 1 = false) by reflexivity; rewrite Hbf` to explicitly reduce, then `split` with `discriminate` and `exfalso` instead of `tauto`.

## Reference Examples Used
- `QCP_examples/QCP_demos_LLM/chars.c` + `chars_proof_manual.v` - CharArray pattern
- `QCP_examples/QCP_demos_LLM/sum.c` - Inv Assert loop invariant pattern
- `QCP_examples/QCP_demos_LLM/kmp_rel.c` - strlen with `where` annotation
- `QCP_examples/QCP_demos_LLM/simple_arith/abs_proof_manual.v` - pure-arithmetic VC pattern
