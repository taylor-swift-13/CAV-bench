# Issues Log — p073_smallest_change

## Case Overview
- Target function: `p073_smallest_change`
- Problem: Count minimum element changes to make an array palindromic
- Proof mode: direct proof
- Deps file (read-only): `deps/p073_smallest_change.v` defines `count_half_mismatches_upto`, `problem_73_spec`, `smallest_change_int_range`, `problem_73_pre`

## Issue 1: Annotation syntax — `2*i` parsed as separating conjunction
- **Symptom**: `bison: syntax error, unexpected PT_IDENT, expecting PT_STARSLASH` at the invariant line
- **Cause**: The `*` in `2*i` was interpreted by the QCP annotation lexer as the separation logic separating conjunction `**`/`*`, not multiplication
- **Fix**: Replaced `2*i <= arr_size` with `i + i <= arr_size`
- **File**: `verify_20260722_0117431984_p073_smallest_change.c:41`

## Issue 2: Annotation syntax — missing parentheses in function call
- **Symptom**: `bison: syntax error, unexpected PT_IDENT, expecting PT_STARSLASH` at column 43
- **Cause**: `count_half_mismatches_upto i lv` used space-separated arguments instead of parenthesized call syntax
- **Fix**: Changed to `count_half_mismatches_upto(i, lv)` to match QCP annotation convention for multi-argument extern function calls
- **File**: `verify_20260722_0117431984_p073_smallest_change.c:42`

## Issue 3: `Z.eqb_neq` is a biimplication in Coq 8.20
- **Symptom**: `Illegal application (Non-functional construction)` when using `Z.eqb_neq _ _ H`
- **Cause**: `Z.eqb_neq` has type `(x =? y) = false <-> x <> y` (biimplication), not a direct implication
- **Fix**: Used `proj2 (Z.eqb_neq _ _) H` to extract the `->` direction
- **File**: `p073_smallest_change_proof_manual.v:62`

## Issue 4: `split_pures` auto-solves `True` goals
- **Symptom**: `Wrong bullet +: No more goals` when proving the `problem_73_pre lv` conjunct
- **Cause**: `problem_73_pre lv` is defined as `True` in the deps file; `split_pures` automatically discharges `True` goals, producing one fewer subgoal than expected
- **Fix**: Removed the extra bullet for `problem_73_pre lv` in both `entail_wit_2_1` and `entail_wit_2_2` proofs
- **File**: `p073_smallest_change_proof_manual.v`

## Issue 5: Bullet conflict in nested `destruct`
- **Symptom**: `Wrong bullet -: Current bullet - is not finished`
- **Cause**: Used `-` bullets for `destruct` subgoals inside a `-` bullet from `split_pure_spatial`
- **Fix**: Changed inner bullets from `-` to `+`
- **File**: `p073_smallest_change_proof_manual.v` (return_wit_1 proof)

## Annotation Design
- **Invariant**: `out == count_half_mismatches_upto(i, lv) && 0 <= i && i + i <= arr_size`
- **Key insight**: The loop condition `i < arr_size - 1 - i` means `2*i < arr_size - 1`, so the loop iterates over the first half of the array, matching `count_half_mismatches_upto(Zlength(lv) / 2, lv)` in the spec
- **No lib changes needed**: All spec definitions are in the read-only deps file; no `common_case_formal_lib` required

## Manual VCs Proven (5 total)
1. `safety_wit_9`: Overflow check for `out + 1` — uses `smallest_change_int_range` with `2*i < Zlength lv`
2. `entail_wit_1`: Loop invariant initialization — `count_half_mismatches_upto(0, lv) = 0`, solved by `pre_process`
3. `entail_wit_2_1`: Loop preservation (mismatch case) — unfolds `count_half_mismatches_upto(i+1, lv)` using `Z2Nat.inj_succ` and `Z2Nat.id`
4. `entail_wit_2_2`: Loop preservation (match case) — same unfolding, with `Z.eqb_refl` for the match condition
5. `return_wit_1`: Loop exit — proves `i = Zlength lv / 2` using `Z.div_mod` and `lia` from the exit condition `i + i >= arr_size - 1` and invariant `i + i <= arr_size`

## Reference Examples Used
- `QCP_examples/QCP_demos_LLM/sum.c` — loop invariant pattern with `ret == sum(sublist(0, i, l))`
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — predicate-first annotation style
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — separation logic proof tactics (`pre_process`, `split_pure_spatial`, `cancel`, `dump_pre_spatial`)

Final Result: Success
