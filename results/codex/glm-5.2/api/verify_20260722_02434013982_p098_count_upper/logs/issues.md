# Issues Log — p098_count_upper

## Case
- C file: `QCP_examples/CAV/verify_20260722_02434013982_p098_count_upper/verify_20260722_02434013982_p098_count_upper.c`
- Target function: `p098_count_upper` (counts uppercase vowels at even indices in a string)
- Mode: direct proof

## Issues Encountered and Resolved

### 1. Safety VCs: `split_pure_spatial` failure (pure-only RHS)
- **Symptom:** `split_pure_spatial` fails with `"RHS must be (pure && spatial) or (spatial && pure)"` on safety VCs (wit_11, 13, 15, 17, 19).
- **Root cause:** The safety VC post-conditions are pure-only (`count + 1 <= INT_MAX && INT_MIN <= count + 1`), with no spatial part. `split_pure_spatial` requires both.
- **Fix:** Used `split_pures` directly (without `split_pure_spatial`) followed by `dump_pre_spatial. lia.` for each pure goal.
- **Reference pattern:** `examples/QCP_demos_LLM/sum_proof_manual.v` and `examples/LLM_bench/Algorithms/house_robber/house_robber_proof_manual.v`.

### 2. QCP `%` operator maps to `Z.rem`, not `Z.modulo`
- **Symptom:** `match goal` patterns using `i mod 2 = 0` or `Z.modulo i 2 = 0` failed to match hypotheses; `assumption` could not find `Z.modulo i 2 = 0`.
- **Root cause:** With `Set Printing All`, the hypothesis is `@eq Z (Z.rem i (Zpos (xO xH))) Z0` — QCP maps C's `%` to `Z.rem` (truncated division remainder), while the original lib lemma `is_even_index_mod_true` expected `Z.modulo` (Euclidean division remainder).
- **Fix:** Added `is_even_index_rem_true` and `is_even_index_rem_false` lemmas to `p098_count_upper_lib.v` that directly accept `Z.rem i 2 = 0` / `Z.rem i 2 <> 0`. Used `assert (Hmod : (i % 2)%Z = 0) by assumption` to extract the hypothesis.

### 3. Nested `match goal` failures
- **Symptom:** Nested `match goal` blocks (e.g., matching both `0 <= i` and `i % 2 = 0` in nested patterns) failed with "No matching clauses for match".
- **Root cause:** Nested `match goal` in Coq has scope/parsing issues, especially with operator notations like `%`.
- **Fix:** Replaced nested `match goal` with sequential `assert ... by assumption` and `match goal with H : ... |- _ => ...` for single-hypothesis extraction.

### 4. Hypothesis name fragility
- **Symptom:** Previous attempt used hardcoded hypothesis names (e.g., `H0` for `0 <= i`), but actual names depend on the number of preceding pure facts in each VC.
- **Fix:** Used `match goal with H : <pattern> |- _ => ...` for all hypothesis references, making proofs robust to hypothesis renumbering.

## Files Modified
- `p098_count_upper_proof_manual.v` — all 14 manual VCs rewritten with correct tactics
- `p098_count_upper_lib.v` — added `is_even_index_rem_true` and `is_even_index_rem_false`

## Final Compilation Status
All files compile in dependency order: deps → lib → goal → proof_auto → proof_manual → goal_check. No `Admitted` or extra `Axiom` in proof_manual.v or lib.v.

Final Result: Success
