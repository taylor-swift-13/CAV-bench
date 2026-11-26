# Issues for verify_20260622_18502922682_p034_unique

## Case
- Target: `p034_unique` (return sorted unique elements of an int array).
- Contract: pre `problem_34_pre(input_l)` with `IntArray::full(l, l_size, input_l)`,
  post `exists data output_l output_size data_l, problem_34_spec(input_l, output_l) && ...`
  where `problem_34_spec` requires `Sorted Z.le output /\ NoDup output /\ (forall z, In z input <-> In z output)`.

## Annotation work
- Added `Inv Assert` to `contains` (prefix/suffix split with `list_not_contains` on the
  already-scanned prefix, plus a return-point `Assert` for the `a[i] == x` branch), modeled
  on the analogous `p026_remove_duplicates` contains annotation.
- Added `Inv Assert` to the main dedup loop in `p034_unique` using the spec predicate
  `unique_first_loop(input_l, i, unique_l)` (defined as
  `output = seen_values (sublist 0 i input)`), plus ownership
  `data_at(out->data, data) * data_at(out->size, 0) *
   IntArray::full(l, l_size, input_l) *
   IntArray::seg(data, 0, output_size, unique_l) *
   IntArray::undef_seg(data, output_size, l_size)`,
  and the pure facts `out != 0`, `data != 0`, `l_size < INT_MAX` (the last one is needed to
  discharge the `sort_int_array` precondition at the loop exit, surfaced as
  `p034_unique_partial_solve_wit_6_pure`).
- Function-level contracts and the original C implementation were preserved (audit's
  source-integrity check passes).

## Symexec
- Symexec ran cleanly after the annotation pass and produced all four target `.v` files.
- Obligations routed to `proof_manual.v`:
  `contains_entail_wit_{1,2,3}`, `contains_return_wit_{1,2}`,
  `p034_unique_entail_wit_{1,2_1,2_2}`, `p034_unique_return_wit_1`.
  Everything else (safety / partial-solve VCs) is discharged by `proof_auto.v` (Admitted
  is the QCP-generated default for those and is accepted by the module-type check).

## Proof work (proof_manual.v)
- `contains_entail_wit_1`: init case, `Exists [] l`, `seg_empty` + `undef_full_to_undef_seg`.
- `contains_entail_wit_2`: found-element case; uses `seg_merge_to_seg` to join the prefix
  and the cons-cell, plus `Znth0_cons` to extract the head equality.
- `contains_entail_wit_3`: not-found step; uses `seg_split_to_seg` to peel the head off
  `seg i n (h::t)`, then `seg_merge_to_seg` to extend the prefix by one, plus
  `sublist_cons1/cons2/self/nil` and `Zsublist_nil` to massage the `sublist` slices.
- `contains_return_wit_1`: loop-exit `i = n` case; collapses the two `seg` pieces via
  `seg_merge_to_seg` after proving `l2 = nil` from the length facts.
- `contains_return_wit_2`: found return; `list_contains` discharged by `in_or_app`.
- `p034_unique_entail_wit_1`: loop entry; `Exists []`, `undef_full_to_undef_seg`, and
  `unique_first_loop input_l 0 []` via `sublist_nil` + `seen_values_aux [] [] = []`.
- `p034_unique_entail_wit_2_1` (not-in-output branch): witness
  `unique_l_2 ++ [Znth i input_l 0]`; `unique_first_loop (i+1) (...)` proved via the helper
  `sublist_extend_one` (sublist 0 (i+1) = sublist 0 i ++ [Znth i input_l 0]) combined with
  `seen_values_aux_app` and the `list_not_contains` hypothesis to pick the `in_dec` branch.
- `p034_unique_entail_wit_2_2` (already-in-output branch): witness `unique_l_2`; same
  `sublist_extend_one` + `seen_values_aux_app` machinery, this time using
  `list_contains` to force the `in_dec = true` branch so `seen_values_aux` is a no-op.
- `p034_unique_return_wit_1` (the functional-correctness obligation): from
  `unique_first_loop input_l l_size unique_l` (i.e. `unique_l = seen_values input_l`),
  `Permutation unique_l sorted_l`, `sorted_int_list_by 1 sorted_l`, and
  `sublist 0 output_size_2 sorted_full_l = sorted_l`, discharge
  `problem_34_spec input_l sorted_l` by:
  - `Sorted Z.le sorted_l` from `sorted_int_list_by 1 sorted_l`;
  - `NoDup sorted_l` from `Permutation_NoDup` + `seen_values_NoDup`;
  - `forall z, In z input_l <-> In z sorted_l` from `Permutation_in` + `Permutation_sym` +
    `seen_values_In` (`In z (seen_values l) <-> In z l`).

## Helper lemmas added in proof_manual.v
- `NoDup_snoc`: `NoDup l -> ~ In x l -> NoDup (l ++ [x])`.
- `seen_values_aux_NoDup`: `NoDup seen -> NoDup (seen_values_aux seen l)`.
- `seen_values_NoDup`: `NoDup (seen_values l)`.
- `seen_values_aux_subset`: `In z (seen_values_aux seen l) -> In z seen \/ In z l`.
- `seen_values_aux_complete`: `In z (seen ++ l) -> In z (seen_values_aux seen l)`.
- `seen_values_In`: `In z (seen_values l) <-> In z l`.
- `sublist_extend_one`:
  `0 <= i < Zlength l -> sublist 0 (i+1) l = sublist 0 i l ++ [Znth i l 0]`
  (built from `sublist_split` + `sublist_single`).

## Final state
- All four target `.v` files compile in dependency order:
  deps -> goal -> proof_auto -> proof_manual -> goal_check.
- `run_audit.sh` reports `[audit] SUCCESS` (source integrity + symexec + full coqc chain).
- `proof_manual.v` contains no `Admitted`; every manual obligation is discharged with a
  real proof using the case facts.

## References consulted
- `QCP_examples/CAV/verify_20260618_16072324621_p026_remove_duplicates/` (same-shape
  dedup example, contains annotation + proof_manual skeleton).
- `QCP_examples/QCP_demos_LLM/{majorityElement,sortArray,int_array_merge_rel}.c` and
  their proof manuals (loop-invariant style, `seg_merge_to_seg` / `seg_split_to_seg`
  usage, `Exists` witness patterns).
- `SeparationLogic/SeparationLogic/ArrayLibCore.v` (`seg_empty`, `seg_unfold`,
  `seg_merge_to_seg`, `seg_split_to_seg`, `undef_full_to_undef_seg`, `seg_length`).
- `SeparationLogic/listlib/General/Length.v` and `Base/Positional.v`
  (`sublist_split`, `sublist_single`, `sublist_cons1/2`, `sublist_self`,
  `Zsublist_nil`, `Znth_sublist0`, `Znth0_cons`).
- `Coq.Sorting.Permutation` (`Permutation_in`, `Permutation_sym`, `Permutation_NoDup`).

Final Result: Success
