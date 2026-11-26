# Issues Log — p073_smallest_change

## Case
- Input C: `p073_smallest_change.c`
- Target function: `p073_smallest_change`
- Workspace: `verify_20260720_19033028197_p073_smallest_change`

## Problem Summary
The C function counts mismatched mirror pairs `(arr[i], arr[arr_size-1-i])` for `i < arr_size-1-i`, returning the minimum number of changes to make the array palindromic. The contract spec `problem_73_spec(lv, out)` requires `out = count_half_mismatches_upto(Zlength lv / 2, lv)`, where `count_half_mismatches_upto` is defined in the deps `.v` file via a nat-fixpoint.

## Annotation Design
- Added one `Inv Assert` loop invariant tracking: `out == count_half_mismatches_upto(i, lv)`, `0 <= i`, `2*i <= arr_size`, `@pre` bridges, preconditions carried forward, and `IntArray::full(arr, arr_size, lv)`.
- Key invariant: `out == count_half_mismatches_upto(i, lv)` — at loop exit `i = arr_size/2 = Zlength lv / 2`, giving `problem_73_spec`.
- Predicate-first: the invariant references the mathematical spec `count_half_mismatches_upto` from the deps file; no algorithm mirror in Rocq.

## Manual VCs (5 total)
1. `safety_wit_9` — overflow check for `out += 1`. Proved by specializing `smallest_change_int_range lv` with `0 <= i` and `2*i < Zlength lv` (from loop condition `i < arr_size - 1 - i`).
2. `entail_wit_1` — loop invariant initialization. Auto-proved by `pre_process` (includes `count_half_mismatches_upto(0, lv) = 0` by computation).
3. `entail_wit_2_1` — loop step (mismatch case). Used helper lemma `count_half_mismatches_upto_succ` to show `count_half_mismatches_upto(i+1, lv) = count_half_mismatches_upto(i, lv) + 1` when `Znth i lv 0 <> Znth (Zlength lv - 1 - i) lv 0`.
4. `entail_wit_2_2` — loop step (match case). Same lemma, if-then-else gives 0.
5. `return_wit_1` — return VC. Derived `i = Zlength lv / 2` from `2*i >= Zlength lv - 1` (exit) and `2*i <= Zlength lv` (invariant) using `Z.div_mod` and `Z.mod_bound_pos`.

## Issues Encountered
1. **`Pos.to_nat (Pos.succ p)` not reducing by `simpl`**: Initial helper lemma used `destruct i` + `simpl` for `Z.pos` case, but `Pos.to_nat (Pos.succ p)` doesn't reduce definitionally. Fixed by using `Z2Nat.inj_add` + `Z2Nat.id` lemmas instead.
2. **`split_pures` auto-proves `True` goals**: `problem_73_pre lv` is defined as `True`, so `split_pures` auto-discharges it, shifting subsequent goal indices. Fixed by skipping the `problem_73_pre` goal.
3. **`Z.eqb_eq` vs `Z.eqb_neq`**: For the `false` branch of `destruct (Z.eqb ...)`, must use `Z.eqb_neq` (not `Z.eqb_eq`) to convert `eqb = false` to `<>`.
4. **Lemma name changes in Coq 8.20**: `Z.div_eq` → `Z.div_mod`, `Z.mod_pos_bound` → `Z.mod_bound_pos`.

## Reference Examples Consulted
- `QCP_examples/QCP_demos_LLM/majorityElement.c` — invariant structure, `@pre` bridges
- `SeparationLogic/examples/QCP_demos_LLM/majorityElement_proof_manual.v` — proof tactic patterns
- `SeparationLogic/examples/QCP_demos_LLM/sortArray2_proof_manual.v` — helper lemma pattern in proof_manual
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — safety_wit proof patterns

## Final Status
- symexec: success
- deps → goal → proof_auto → proof_manual → goal_check: all compile
- No `Admitted` or `Axiom` in `proof_manual.v`
- Original C program and function contract unchanged

Final Result: Success
