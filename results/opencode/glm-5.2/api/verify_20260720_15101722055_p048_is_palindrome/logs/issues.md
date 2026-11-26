# Issues Log — p048_is_palindrome

## Case
- Target function: `p048_is_palindrome`
- Input C: `p048_is_palindrome.c`
- Workspace: `verify_20260720_15101722055_p048_is_palindrome`
- Proof type: direct proof

## Issue 1: Missing loop invariant
- **Symptom**: symexec fatal error "Lack of assertions in some paths for the loop!" at line 57:4 (the `while` loop).
- **Root cause**: The `while (i < j)` loop had no `Inv Assert`.
- **Fix**: Added a predicate-first loop invariant expressing the core mathematical property:
  - `i + j == n - 1` (pointer-sum invariant)
  - `forall k, 0 <= k < i -> Znth(k, l, 0) == Znth(n - 1 - k, l, 0)` (all checked pairs match)
  - Variable bounds, array resource, and supporting facts from the function preconditions.

## Issue 2: `->` vs `=>` in annotation forall
- **Symptom**: symexec error "No such member `Znth'" at the loop.
- **Root cause**: Used `->` for implication inside the `forall` in the Inv Assert. QCP annotations require `=>` for implication.
- **Fix**: Changed `->` to `=>` in the forall: `(forall (k: Z), (0 <= k && k < i) => Znth(k, l, 0) == Znth(n - 1 - k, l, 0))`.

## Issue 3: Missing facts in loop invariant (no-zero, text==text@pre)
- **Symptom**: After first successful symexec, manual VCs `return_wit_1` and `return_wit_2` had the no-zero forall and `text_pre` array in their conclusions but NOT in their preconditions — making them unprovable.
- **Root cause**: The invariant didn't carry through two facts needed by the function's `Ensure`:
  1. `(forall k, 0 <= k < n => Znth(k, l, 0) != 0)` — the no-terminator-in-content fact.
  2. `text == text@pre` — needed because the Ensure's array resource is at `text_pre` while the invariant tracks `text`.
- **Fix**: Added both facts to the Inv Assert and re-ran symexec. After the fix, all 4 manual VCs had complete preconditions.

## Issue 4: Proving the 4 manual VCs
- **VCs**: `entail_wit_2` (invariant step), `return_wit_1` (return 1 after loop), `return_wit_2` (return 0 inside loop), `return_wit_3` (return 1 for empty string).
- **Key lemmas used**: `app_Znth1` from `ListLib.General.Length` (for connecting `Znth i (app l [0]) 0` with `Znth i l 0` when `0 <= i < Zlength l`).
- **Proof techniques**:
  - `entail_wit_2`: Case split on `k < i` vs `k = i`. For `k = i`, used `app_Znth1` to convert the text[i]==text[j] equality from array-content form to list form.
  - `return_wit_1`: Unfolded `problem_48_spec l 1` to `palindrome l`; proved via `i >= j` and `i + j = n-1` giving `2k < 2i` for all relevant k.
  - `return_wit_2`: Unfolded `problem_48_spec l 0` to `~palindrome l`; proved by instantiating palindrome at `k = i` and using `app_Znth1` to connect the array-read inequality.
  - `return_wit_3`: `n = 0` makes `palindrome l` vacuously true.
- **Hypothesis naming**: Used `match goal with` patterns to robustly find hypotheses by type (avoiding hardcoded names like H0, H1, etc.).

## Final verification
- All 4 manual VCs proved with real proofs (no `Admitted`, no `Axiom`).
- `proof_manual.v` contains only 4 witness Lemma proofs — no helper lemmas, no new `Definition`/`Fixpoint`/`Inductive`/`Notation`/`Axiom`.
- Full coqc compilation sequence (deps → goal → proof_auto → proof_manual → goal_check) passes.
- All temporary files (.tmp, .vo, .glob, .aux, .vok, .vos) cleaned up.

Final Result: Success
