Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260626_2319131215_p029_filter_by_prefix Require Import p029_filter_by_prefix_goal.
From SimpleC.EE.CAV.verify_20260626_2319131215_p029_filter_by_prefix Require Import p029_filter_by_prefix_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p029_filter_by_prefix.
Local Open Scope sac.

Ltac c29_row_facts :=
  match goal with
  | Hwf : rows_well_formed_29 ?rs ?n |- context[row_payload_z_29 (Znth ?i ?rs nil)] =>
      let Hrow := fresh "Hrow" in
      let Hvalid := fresh "Hvalid" in
      let Hlt := fresh "Hlt" in
      let Hlen := fresh "Hlen" in
      pose proof (rows_well_formed_29_row rs n i Hwf ltac:(lia))
        as [Hrow [Hvalid [Hlt Hlen]]]
  end.

Lemma proof_of_filter_by_prefix_entail_wit_1 : filter_by_prefix_entail_wit_1.
Proof.
  left.
  pre_process_default.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  unfold store_string.
  sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 strings_size_pre).
  rewrite (PtrArray.seg_empty retval_3 0 0).
  entailer!.
  apply filter_prefix_state_29_initial.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_2 : filter_by_prefix_entail_wit_2.
Proof.
  left.
  pre_process_default.
  c29_row_facts.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    Exists output_ptrs_2.
    Exists output_rows_2.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    unfold store_string.
    rewrite <- Hlen, <- Hrow.
    entailer!.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_4 : filter_by_prefix_entail_wit_4.
Proof.
  left.
  pre_process_default.
  c29_row_facts.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  rewrite <- Hlen, <- Hrow.
  entailer!.
  eapply strncmp_result_prefix_match_29; eauto.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_5 : filter_by_prefix_entail_wit_5.
Proof.
  right.
  pre_process_default.
  Exists (app output_rows_2 (cons (Znth i rows nil) nil)).
  rewrite sizeof_ptr.
  assert (Hreorder :
    (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows **
     ((strings_pre + i * 4) # Ptr |-> row_ptr)) **
    CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)
    |--
    ((strings_pre + i * 4) # Ptr |-> row_ptr) **
    CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil) **
    CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
  { entailer!. }
  sep_apply Hreorder.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  assert (Hlen_rows :
    output_size + 1 = Zlength (output_rows_2 +:: Znth i rows nil)).
  {
    rewrite Zlength_app_cons.
    lia.
  }
  assert (Hlen_ptrs :
    output_size + 1 = Zlength (output_ptrs_2 +:: row_ptr)).
  {
    rewrite Zlength_app_cons.
    lia.
  }
  assert (Hstate :
    filter_prefix_state_29 rows prefix_l (i + 1)
      (output_rows_2 +:: Znth i rows nil)).
  {
    destruct PreH13 as [Hrows _].
    eapply filter_prefix_prefix_29_step_add; eauto.
    rewrite Hrows. lia.
  }
  entailer!.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_6 : filter_by_prefix_entail_wit_6.
Proof.
  left.
  pre_process_default.
  c29_row_facts.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  rewrite <- Hlen, <- Hrow.
  entailer!.
  eapply strncmp_result_prefix_nomatch_29; eauto.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_7 : filter_by_prefix_entail_wit_7.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  rewrite sizeof_ptr.
  assert (Hreorder :
    (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows **
     ((strings_pre + i * 4) # Ptr |-> row_ptr)) **
    CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)
    |--
    ((strings_pre + i * 4) # Ptr |-> row_ptr) **
    CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil) **
    CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
  { entailer!. }
  sep_apply Hreorder.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  assert (Hstate :
    filter_prefix_state_29 rows prefix_l (i + 1) output_rows_2).
  {
    destruct PreH13 as [Hrows _].
    eapply filter_prefix_prefix_29_step_skip; eauto.
    rewrite Hrows. lia.
  }
  entailer!.
Qed.

Lemma proof_of_filter_by_prefix_return_wit_1 : filter_by_prefix_return_wit_1.
Proof.
  left.
  pre_process_default.
  Exists data_2.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists output_size_2.
  entailer!.
  eapply problem_29_spec_z_of_filter_state.
  replace (Zlength rows) with i; [exact PreH15 |].
  destruct PreH11 as [Hrows _].
  lia.
Qed.

Lemma proof_of_filter_by_prefix_partial_solve_wit_4_pure_split_goal_1 :
  filter_by_prefix_partial_solve_wit_4_pure_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  subst plen.
  unfold string_length.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_filter_by_prefix_partial_solve_wit_4_pure :
  filter_by_prefix_partial_solve_wit_4_pure.
Proof.
  left.
  pre_process_default.
  unfold store_string.
  entailer!; try lia.
  subst plen.
  unfold string_length.
  apply Zlength_nonneg.
Qed.
