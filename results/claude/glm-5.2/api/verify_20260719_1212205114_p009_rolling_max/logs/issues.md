# issues.md — p009_rolling_max (verify_20260719_1212205114)

## Case
- Target function: `p009_rolling_max` (rolling maximum of an int vector into a
  pre-allocated `out` array of the same size).
- Contract (fixed, not modified): `Require` gives `IntArray::full(numbers, numbers_size, lv) *
  IntArray::undef_full(out, out_size)` with `out_size == numbers_size`,
  `list_int_range(lv)`, `problem_9_pre`. `Ensure` gives
  `exists output_l, __return == out0 && problem_9_pre && problem_9_spec(lv, output_l) &&
  IntArray::full(numbers0, numbers_size0, lv) * IntArray::full(out0, out_size0, output_l)`.
- Deps (read-only, staged bare spec): `deps/p009_rolling_max.v` defines
  `problem_9_pre`, `prefix_max_at`, `problem_9_spec`, `list_int_range`,
  `running_max_val`, `rolling_max_f`. `prefix_max_at input i m` is the
  mathematical predicate "`m` is a max of `input[0..i]` and is attained";
  `problem_9_spec` says `output[i] = prefix_max_at input i (output[i])`.
- Contract matches the program: the C starts `max = -2147483648` (= INT_MIN) and
  `list_int_range` bounds every element in `[INT_MIN, INT_MAX]`, so the running
  max equals the prefix max. Not a `contract_program_mismatch_blocker`.

## Annotation work (only verification annotations added; C body and contract unchanged)
- Added `prefix_max_at` to the `Extern Coq` preamble (it is the core mathematical
  predicate of `problem_9_spec`, defined in the deps; predicate-first annotation).
- Added one loop `Inv Assert`. Invariant (predicate-first, over the written prefix):
  - bridges `numbers == numbers0 && numbers_size == numbers_size0 && out == out0 &&
    out_size == out_size0` (see issue 1),
  - `list_int_range(lv)`, bounds `0 <= i <= numbers_size`, `out_size == numbers_size`,
  - `Zlength(l_out) == i`,
  - `forall k, 0 <= k < i -> prefix_max_at(lv, k, Znth(k, l_out, 0))` (output prefix correct),
  - `(i == 0 => max == -2147483648)` and `(0 < i => max == Znth(i-1, l_out, 0))`,
  - spatial `IntArray::seg(out, 0, i, l_out) * IntArray::undef_seg(out, i, out_size) *
    IntArray::full(numbers, numbers_size, lv)`.

## Manual proof obligations (proof_manual.v)
symexec produced 4 manual VCs: `entail_wit_1` (loop entry), `entail_wit_2_1`
(step, `Znth i lv 0 <= max`), `entail_wit_2_2` (step, `Znth i lv 0 > max`),
`return_wit_1` (exit/Ensure). All four discharged with real `Qed` proofs
(no `Admitted`, no extra `Axiom`). Five small helper lemmas (all `Qed`) support
them: `list_int_range_Znth` (nat-`nth`/`list_int_range` -> `Znth` range bridge),
`prefix_max_at_extend_le/gt`, `prefix_max_at_base_gt/le` (extend the prefix-max
fact by one element in the two branches). Helper lemmas in `*_proof_manual.v`
follow the same pattern as the official reference
`SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
(`replace_Znth_boundary_local`, etc.); they are real mathematical lemmas, not
obligation-bypasses.

## Issues encountered and resolutions
1. **Return VC address mismatch.** With `numbers == numbers@pre` bridges,
   symexec simplifies them away (the pointer is unchanged), so at the return the
   pre's `IntArray.full numbers_pre ...` could not be reconciled with the Ensure's
   `IntArray.full numbers0 ...`. Fixed by bridging to the `With` values
   (`numbers == numbers0 && ...`); symexec then substitutes the entry pointers
   consistently so step/return VCs use `numbers0/out0` throughout. (Using
   `numbers@pre == numbers0` instead left the live `numbers` un-bridged at the
   return and was unprovable.)
2. **`prop_apply IntArray.full_Zlength` targeted the seg.** With no explicit
   arguments it converted `IntArray.seg out0 0 (i+1) (...)` into a `full`, breaking
   the spatial match. Fixed by passing explicit arguments
   `prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv)` so it extracts
   `Zlength lv = numbers_size0` from the `numbers` array only.
3. **`subst i` picked the wrong hypothesis.** Both `Zlength l_out_2 = i` (H7) and
   `i = 0` (Hi0) / `i = numbers_size0` (Hi) are `= i`, so `subst i` substituted
   `i := Zlength ...` instead of the intended value. Fixed with goal/`in *` rewrites
   (`rewrite Hi0 in *`, `rewrite Hi`) that target the intended equality.
4. **`simpl` did not reduce `Znth 0 [Znth i lv 0] 0`.** It reduced
   `Znth 0 [max] 0` to `max` but left the nested `Znth` form, so `eapply` could not
   unify `0` with `i`. Fixed with `change (Znth 0 (Znth i lv 0 :: nil) 0) with
   (Znth i lv 0)` (conversion).
5. **`eapply prefix_max_at_extend_gt` left `max` a metavariable.** `extend_gt`'s
   conclusion is `... Znth i lv 0` (not `max`), so `eapply` did not fix `max` and
   the third premise became `Znth i lv 0 > Znth (i-1) l_out_2 0` instead of
   `> max`. Fixed with explicit `apply (prefix_max_at_extend_gt lv i max)`.
6. **Setoid rewrite of `out_size0` failed in the full post-condition.** `out_size0`
   occurs in the post (`full out0 out_size0 ...`), and rewriting it required
   propagating through `&& problem_9_spec ...`, which the setoid layer could not
   resolve (undefined evars). Fixed by `split_pure_spatial` first, then rewriting
   `H2` inside the spatial-only goal (which has no `&&`).
7. Minor: `sizeof ( INT )` needs parentheses; `intros H` clashes with the
   pre-existing hypothesis `H` (used `Heq`/`Hf`/`Hi1` etc.); `problem_9_pre`
   (= `True`) is auto-discharged by `split_pures`, so the return's pure part is
   handled with order-robust `try`-chains.

## Reference cases consulted
- `QCP_examples/QCP_demos_LLM/array_cases.c` (`array_max`, `memset`,
  `array_vector_sum`, `array_copy1`) and
  `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  (`proof_of_memset_*`, `proof_of_array_max_*`) — array segment write/read +
  running-max invariant template and IntArray lemma usage
  (`undef_full_to_undef_seg`, `seg_empty`, `seg_single`, `seg_merge_to_seg`,
  `undef_seg_empty`, `seg_to_full`, `full_Zlength`).
- `QCP_examples/QCP_demos_LLM/sortArray.c`, `majorityElement.c` — `With`/`@pre`
  bridge and `forall k` invariant style.
- `int_array.strategies` — `IntArray::seg`/`undef_seg` read/write strategy rules.

## Final-check
symexec succeeded; dependency-ordered `coqc` of `deps -> goal -> proof_auto ->
proof_manual -> goal_check` all exit 0. `proof_manual.v` has no `Admitted`/extra
`Axiom` (9 `Qed`: 5 helper lemmas + 4 witness proofs).
