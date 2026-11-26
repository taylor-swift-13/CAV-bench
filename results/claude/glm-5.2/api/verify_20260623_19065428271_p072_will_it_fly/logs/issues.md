# Issues — p072_will_it_fly

## Case
`QCP_examples/CAV/verify_20260623_19065428271_p072_will_it_fly/verify_20260623_19065428271_p072_will_it_fly.c`
Target function: `p072_will_it_fly`. Contract (problem_72_pre / problem_72_spec / will_it_fly_int_range) staged read-only in `deps/p072_will_it_fly.v`.

Program semantics: returns 1 iff `lv` is a palindrome (`lv = rev lv`) AND the element sum `<= w`; returns 0 otherwise (mismatch inside loop, or sum > w after loop).

## Annotation work
Added a single `Inv Assert` over the `for` loop (predicate-first, no Rocq algorithm mirror):
- `0 <= i <= q_size`, `q_size == Zlength(lv)`, bridges to `@pre`;
- `s == sum(sublist(0, i, lv))` — accumulated sum of the processed prefix;
- `(forall (k: Z), (0 <= k && k < i) => Znth(k, lv, 0) == Znth(Zlength(lv) - 1 - k, lv, 0))` — palindrome property of the processed prefix;
- `problem_72_pre(lv, w)`, `will_it_fly_int_range(lv)`, `IntArray::full(q, q_size, lv)`.

Function-level `Require`/`Ensure` left untouched (contract preserved).

### Annotation errors hit and fixed
1. First attempt used curried application `sum(sublist 0 i lv)` — QCP parser needs comma/paren form `sum(sublist(0, i, lv))`. Fixed.
2. `forall k, ... -> ...` is not valid QCP annotation syntax; switched to `(forall (k: Z), (cond) => body)` (cf. `array_cases.c`).
3. Empty 0-byte `proof_manual.v` left by staging blocked symexec from emitting manual obligations (`manual proof file not updated`); removed it and re-ran symexec.

## Symexec
After the annotation fixes, symexec ran clean and produced 6 manual obligations:
`safety_wit_7` (overflow of `s += q[i]`), `entail_wit_1` (loop init), `entail_wit_2` (loop step), `return_wit_1/2/3` (return 1, return 0 after loop, return 0 on mismatch).

## Proof work (proof_manual.v)
All 6 manual obligations discharged with real proofs; no `Admitted`, no extra `Axiom`.

Helper lemmas (all genuinely proved, used by witness proofs):
- `nth_rev_helper`: `nth n (rev l) d = nth (length l - 1 - n) l d` for `n < length l` (induction on l; uses `app_nth1`/`app_nth2` with explicit `with` args to avoid spurious matches against `a :: l` which is convertible to `[a] ++ l`).
- `pal_rev`: element-wise palindrome (`forall k, Znth k lv 0 = Znth (Zlength lv - 1 - k) lv 0`) `-> lv = rev lv`, via `list_eq_ext` + `nth_rev_helper`.
- `pal_rev_neg`: mismatch at a valid index `-> lv <> rev lv`.
- `sum_fold_left_eq`: `sum l = fold_left (fun acc x => acc + x) l 0` (links `sum` to the spec's `fold_left`).

Witness proof outlines:
- `safety_wit_7`: `s + Znth i lv 0 = sum (sublist 0 (i+1) lv)` via `sublist_split`/`sum_app`/`sublist_single`; bounded by `will_it_fly_int_range` instantiated at `i+1`.
- `entail_wit_1`: solved by `pre_process` (init invariant trivially holds).
- `entail_wit_2`: order-independent `first`-based dispatch over `split_pures` conjuncts (the `split_pures` order differs from the textual goal order); sum step via the same sublist lemmas; palindrome-prefix extension uses the loop-branch equality `Znth i lv 0 = Znth (q_size_pre - 1 - i) lv 0` for the `k = i` case.
- `return_wit_1`: `problem_72_spec lv w 1` reduces to `lv = rev lv /\ fold_left <= w`; uses `pal_rev` (with `i = Zlength lv`) and `sum_fold_left_eq` + `sublist_self` to relate `fold_left` to `s <= w`.
- `return_wit_2`: `Z.eqb 0 1 = true` is false, so the iff reduces to `~(palindrome /\ sum<=w)`; `fold_left = s > w` gives the contradiction.
- `return_wit_3`: mismatch at `i` gives `lv <> rev lv` via `pal_rev_neg`, contradicting the conjunction.

### Proof issues hit and fixed
- `rev_cons` not present in this Coq version; derived `rev (a::l) = rev l ++ [a]` by `simpl; reflexivity`.
- `nth_rev` not available; proved `nth_rev_helper` by induction.
- `app_nth2` (and `app_nth1`) must be applied with explicit `with (l := rev l) ...` because `a :: l` is convertible to `[a] ++ l` and a bare `rewrite app_nth2` matched the wrong subterm and tried to discharge a false side condition with `lia`.
- Nat arithmetic inside `nth_rev_helper` needed `%nat` annotations because a global `Z_scope` is opened by upstream imports.
- `Z.lt_dec`/`Z.lt_le_dec` not in scope; used `Z_lt_le_dec`.

## Final check
Dependency-ordered `coqc` (deps → goal → proof_auto → proof_manual → goal_check) all compile. `run_audit.sh` reports `[audit] SUCCESS` (source-integrity + symexec + full coqc chain). proof_manual contains no `Admitted`/`Axiom` (the only occurrence of the string "Admitted" is inside a comment).

No `contract_program_mismatch_blocker`: the contract and program semantics agree.
