# issues.md — verify_20260712_04575632639_p033_sort_third

Case: `p033_sort_third` — returns a copy of `l` where values at indices divisible by 3
are sorted ascending, other indices unchanged. Proof reuses the deps helper predicates
(`third_count`, `third_values_prefix`, `sort_third_output_prefix`, `choose_sort_third_value`,
`nonthird_values_prefix`, `sorted_ascending`, `problem_33_spec`).

## Reference examples read
- `QCP_examples/QCP_demos_LLM/sortArray.c` + `sortArray_proof_manual.v` — array/Permutation
  invariant + `Exists`/`entailer!`/`split_pure_spatial` tactic style.
- `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v` — canonical
  `undef_full → seg 0 0 + undef_seg` entry conversion (`sep_apply_l_atomic
  IntArray.undef_full_to_undef_seg` + `IntArray.seg_empty` / `IntArray.full_empty`).
- `SeparationLogic/SeparationLogic/ArrayLibCore.v` — `full_empty`, `seg_empty`,
  `undef_full_to_undef_seg`, `full x n l := seg x 0 n l`.
- `SeparationLogic/listlib/{Base/Positional.v,General/Length.v}` — `Znth`, `sublist`,
  `Znth_sublist0`, `Zlength_app_cons`, `app_Znth1/2`, `sublist_split`, `sublist_single`,
  `sublist_self`, `Znth0_cons`.

## Issues encountered and resolutions

1. **`cannot find the program variable j in assertion`** at `j = 0;`.
   - Cause: `j` is a function-scope local declared `int j;` but not referenced in the
     loop-1 `Inv Assert` / post-loop `Assert`; QCP full-assertions pull local stores in by
     mention, so `j`'s store slot was dropped, and the later `j = 0` had no cell to write.
   - Fix: carry `undef_data_at(&j)` in the loop-1 invariant and the post-loop Assert.
     (First tried `data_at(&j, jv)` which forced an undef→defined store conversion with no
     clean lemma; `store_int_undef_store_int` only goes defined→undef. Switched to
     `undef_data_at(&j)` so both sides are `undef_store_int` and cancel directly.)

2. **`return_wit_1` needed `l = l_pre` / `l_size = l_size_pre` but had no bridge.**
   - Cause: dropped the `@pre` bridges for the `l`/`l_size` parameters (unlike sortArray's
     `nums == nums@pre`). Generic loop-carried `l`/`l_size` were disconnected from the
     parameter values, so the final `IntArray::full(l, l_size, input_l) |-- full(l_pre,...)`
     entailment was unprovable.
   - Fix: added `l == l@pre && l_size == l_size@pre` to both invariants and the Assert.
     QCP then substitutes `l_size_pre`/`l_pre` throughout, simplifying every witness.

3. **`Exists (@nil Z)` type error `cannot unify "list Z" and "Z"`.**
   - Cause: after regenerating the annotated C I recompiled nothing; `proof_manual` imported
     a **stale `goal.vo`** whose RHS still had the extra `EX jv:Z`.
   - Fix: recompile `goal.v` → `goal.vo` (and `proof_auto`) after every annotation change,
     before compiling `proof_manual`.

4. **`subst i` in return_wit_1 picked the wrong equation** (`i = Zlength dl` instead of the
   asserted `i = l_size_pre`, rewriting `i → Zlength dl`).
   - Fix: avoid `subst i`; keep `i`, add `Hil : i = l_size_pre` and bridge with `rewrite Hil`.

5. **`entailer!` renames/clears hypotheses**, so post-`entailer!` `rewrite H17` failed.
   - Fix: prove `problem_33_spec` (via `sort_third_correct`) as a named `assert` **before**
     `entailer!`, so `entailer!` discharges it by assumption.

## Proof structure (proof_manual.v, all Qed, no Admitted/Axiom)
- Pure helpers (proved once, ~40 lemmas): `third_count` arithmetic via `Z.quot_div_nonneg`
  + `Z.rem_mod_nonneg` (`tc_div/tc_bounds/tc_mono/tc_div3/tc_step_mul3/tc_step_nonmul3/
  loop1_exit`); snoc + `Zlength` equations for `third_values_prefix` / `sort_third_output_prefix`
  / `nonthird_values_prefix` (definitional `..._nat (S k)` equations + `Z2Nat.id`);
  `Znth_sop`, `sublist_snoc`, `choose_mul3/choose_nonmul3`.
- Two nat-induction Permutation lemmas: `third_partition_perm` (input ~ thirds++nonthirds)
  and `output_partition_perm` (output ~ sorted_thirds++nonthirds), combined in
  `sort_third_correct` with `Permutation (third_values_prefix T input) sorted_l` to give the
  full `problem_33_spec` (Permutation + non-third preservation + third-index sortedness).
- 7 witnesses: entries convert `undef_full → seg/undef_seg`; loop-body witnesses cancel the
  strategy-grown array and discharge the prefix `snoc`/`third_count` step obligations;
  `return_wit_1` applies `sort_third_correct`.

## Final-check
`symexec` clean; dependency-ordered `coqc` passes:
`deps → goal → proof_auto → proof_manual → goal_check` all compile; `proof_manual.v` has
0 `Admitted`/`Axiom` (the 35 `Admitted` in the tool-generated `proof_auto.v` are normal QCP
output and untouched). Contract (`Require`/`Ensure`) and original C implementation preserved;
only verification annotations (`Inv Assert`, `Assert`, `undef_data_at(&j)`, `@pre` bridges) added.
