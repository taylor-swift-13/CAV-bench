# Issues - p085_add

## Case
- **Input C**: `QCP_examples/CAV/verify_20260720_20183213408_p085_add/verify_20260720_20183213408_p085_add.c`
- **Target function**: `p085_add` (sum even elements at odd indices)
- **Spec deps**: `deps/p085_add.v` (defines `sum_even_at_odd_upto`, `add_int_range`, `problem_85_pre`, `problem_85_spec`)

## Issue 1: Missing loop invariant
- **Symptom**: Original C had no `Inv Assert` for the `for` loop. symexec requires a loop invariant to generate provable VCs.
- **Fix**: Added loop invariant capturing:
  - `s == sum_even_at_odd_upto(i, lv)` (partial sum of even elements at odd indices up to index `i`)
  - `0 <= i && i * 2 <= lst_size` (loop counter bounds; upper bound ensures clean exit: `i = Zlength(lv)/2`)
  - `lst == lst@pre && lst_size == lst_size@pre` (frame: pointer/size unchanged, needed for return VC spatial matching)
  - Precondition facts preserved: `lst_size == Zlength(lv)`, `problem_85_pre(lv)`, `add_int_range(lv)`, `IntArray::full(lst, lst_size, lv)`

## Issue 2: Annotation function application syntax
- **Symptom**: symexec parse error on `sum_even_at_odd_upto i lv` (space-separated args).
- **Fix**: QCP annotations use C-style `f(a, b)` syntax: `sum_even_at_odd_upto(i, lv)`.

## Issue 3: `%` operator maps to `Z.rem`
- **Finding**: The C `%` operator in symexec-generated goals maps to `Z.rem` (truncation toward zero), matching the `Z.rem` used in `sum_even_at_odd_upto_nat`'s evenness check `Z.eqb (Z.rem x 2) 0`. This ensures the C branch condition and the Coq spec agree.

## Issue 4: `Z.to_nat (i+1) = S (Z.to_nat i)` proof
- **Symptom**: `simpl` failed to reduce `Z.to_nat 1` to `1%nat` after `Z2Nat.inj_add`.
- **Fix**: Explicitly assert `Z.to_nat 1 = 1%nat by reflexivity`, rewrite, then `lia`.

## Issue 5: `Z.div_unique` conclusion direction
- **Symptom**: `apply Z.div_unique` failed because the lemma concludes `q = a / b` but the goal was `lst_size_pre / 2 = i`.
- **Fix**: Added `symmetry` before `apply Z.div_unique`.

## Manual VCs proven (6 total)
1. `safety_wit_14` — overflow safety for `s += lst[i*2+1]` when element is even; discharged via `add_int_range` hypothesis.
2. `entail_wit_1` — invariant initialization (i=0, s=0); auto-discharged by `pre_process` (computational: `sum_even_at_odd_upto 0 lv = 0`).
3. `entail_wit_2_1` — invariant preservation (even branch): `s + Znth(2i+1) lv 0 = sum_even_at_odd_upto (i+1) lv`.
4. `entail_wit_2_2` — invariant preservation (odd branch): `s = sum_even_at_odd_upto (i+1) lv`.
5. `return_wit_1` — postcondition: `s = sum_even_at_odd_upto (Zlength lv / 2) lv` via `Z.div_unique`.

## Reference examples used
- `QCP_examples/QCP_demos_LLM/sum.c` — loop invariant pattern with partial sum `ret == sum(sublist(0, i, l))`.
- `SeparationLogic/examples/QCP_demos_LLM/sum_proof_manual.v` — proof tactic patterns (`pre_process`, `split_pures`, `split_pure_spatial`, `cancel`, `dump_pre_spatial`).

## Final status
- All 6 manual VCs proven with real proofs (no `Admitted`, no extra `Axiom`).
- Full compilation chain: deps → goal → proof_auto → proof_manual → goal_check — all pass.
- Original C implementation and function contract unchanged.
