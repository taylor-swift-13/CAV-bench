# Issues — verify_20260712_06074114237_p034_unique

Target function: `p034_unique` (sorted-unique of an int array), plus helper `contains`.

## Contract / annotation shape

- Function `Require`/`Ensure` for `p034_unique`, `contains`, `sort_int_array`,
  `malloc_int_array*` were already given and left unchanged.
- Only verification annotations were added: two `Inv Assert` loop invariants
  (the `contains` linear-search loop and the `p034_unique` dedup loop). No
  executable statement or function contract was modified.
- The read-only deps spec `deps/p034_unique.v` supplies the external predicates
  (`problem_34_spec`, `list_contains/list_not_contains`, `unique_first_loop`
  built on `seen_values`/`seen_values_aux`, `sorted_int_list_by`). These are the
  mandated logical vocabulary, so the invariants use `unique_first_loop input_l i seen`
  as the dedup-loop logical property and `list_not_contains x (sublist 0 i l)`
  for `contains`.

## Reference examples actually consulted

- `QCP_examples/QCP_demos_LLM/array_cases.c` and
  `SeparationLogic/examples/QCP_demos_LLM/array_cases_proof_manual.v`
  — canonical template for `IntArray::seg`/`undef_seg` array-prefix building
  invariants and the init/step/return entailment tactics
  (`undef_full_to_undef_seg`, `seg_empty`, `sublist_split`, `sublist_single`,
  `sublist_self`, `split_pure_spatial`, `cancel`, `split_pures`, `dump_pre_spatial`).
- `SeparationLogic/examples/QCP_demos_LLM/sll_proof_manual.v` — `Left`/`Right`
  disjunction handling and plain `cancel.` usage.
- Library lemma sources: `SeparationLogic/listlib/General/Length.v`
  (`sublist_split`, `sublist_single`, `sublist_self`, `Zlength_*`),
  `SeparationLogic/SeparationLogic/ArrayLibCore.v` (`seg_empty`,
  `undef_full_to_undef_seg`).

## Manual proof obligations (proof_manual.v)

8 manual VCs, all discharged with real proofs. Helper lemmas proven at the top
of proof_manual.v (deps lib is read-only, so helpers about `seen_values` live
in the manual file):
- `seen_values_aux_app`, `seen_values_snoc` — append/snoc unfolding of the dedup.
- `seen_values_aux_In`, `seen_values_In` — membership preservation.
- `NoDup_snoc`, `seen_values_aux_NoDup`, `seen_values_NoDup` — no-duplicates.
- `Znth_In_Z`, `sublist_extend` — index/sublist bridges.
- `contains`: entry/step use `~In` over `sublist 0 (i+1)`; return-0 via
  `sublist_self`; return-1 via `Znth_In_Z`.
- `p034_unique` step VCs: `seen_values_snoc` + `in_dec` case split against
  `list_contains`/`list_not_contains` from the `contains` call.
- `p034_unique` return VC: `problem_34_spec` from sort's
  `sorted_int_list_by 1` (Sorted), `seen_values_NoDup` + `Permutation_NoDup`
  (NoDup), and `seen_values_In` + `Permutation_in` (membership set equality).

## Problems hit and fixes

1. `seen_values_aux_In` forward branch: goal RHS is
   `In z acc \/ (x = z \/ In z xs)`; the `In z xs` case needs `right; right`,
   not `right`. Fixed.
2. Plain `cancel.` (no argument) only cancels a single spatial conjunct and does
   NOT close an entailment whose premise/goal hold the same atoms in a different
   order. For `p034_unique_entail_wit_2_1`, `_2_2`, and `return_wit_1` (which
   carry `seg`/`undef_seg`/`full` plus the two struct-field `|->` conjuncts,
   reordered between premise and goal) I diagnosed the leftover via a `.tmp`
   probe and switched to explicit `cancel <pred>` per atom, including the
   struct-field terms `((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> _)`.
   `contains_*` and `entail_wit_1` had a single/already-aligned spatial and
   closed with plain `cancel.`.

## Final compile status

Dependency-ordered `coqc` all pass:
`deps/p034_unique -> goal -> proof_auto -> proof_manual -> goal_check`.
`goal_check.v` instantiates `VC_Correct` with `proof_auto` + `proof_manual`,
so every VC (incl. the 8 manual ones) is genuinely discharged. No
`Admitted`/`admit`/`Abort`/extra `Axiom` in proof_manual.v.
