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
From SimpleC.EE.CAV.proof_20260713_0210442389_p149_sorted_list_sum Require Import p149_sorted_list_sum_goal.
From SimpleC.EE.CAV.proof_20260713_0210442389_p149_sorted_list_sum Require Import p149_sorted_list_sum_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p149_sorted_list_sum.
Local Open Scope sac.

Lemma proof_of_sorted_list_sum_entail_wit_1 : sorted_list_sum_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil (@list Z)).
  rewrite (PtrArray.seg_empty retval_2 0 0).
  entailer!.
  unfold filter_even_state_149, filter_even_prefix_149.
  split; [destruct PreH5 as [Hlen _]; lia |].
  simpl. reflexivity.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_2 : sorted_list_sum_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst_pre i lst_size_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    Exists output_ptrs_2.
    Exists output_rows_2.
    unfold StorePtrAsElement.storeA, store_string.
    rewrite sizeof_ptr.
    change
      (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil))
         (Znth i rows nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows nil))
         (Znth i rows nil)).
    pose proof PreH10 as Hwf_rows.
    unfold rows_well_formed_149 in Hwf_rows.
    destruct Hwf_rows as [_ [_ Hwf_rows]].
    specialize (Hwf_rows i).
    assert (0 <= i < lst_size_pre) by lia.
    specialize (Hwf_rows H).
    destruct Hwf_rows as [Hrow [Hvalid Hstrlen]].
    entailer!.
    - rewrite Hrow. rewrite c_string_Zlength. cancel.
    - rewrite Hrow. symmetry. apply c_string_Zlength.
    - exact Hstrlen.
    - exact Hvalid.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_4 : sorted_list_sum_entail_wit_4.
Proof.
  pre_process.
  Exists output_rows_next.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (store_string row_ptr (row_payload_z_149 (Znth i rows nil))).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
    cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (((lst_pre + (i * sizeof(PTR))) # Ptr |-> row_ptr)).
    cancel (PtrArray.seg data 0 output_size output_ptrs_2).
    cancel (PtrArray.undef_seg data output_size lst_size_pre).
  - split_pures; try assumption.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_5 : sorted_list_sum_entail_wit_5.
Proof.
  pre_process.
  Exists (app output_ptrs_2 (cons row_ptr nil)).
  Exists output_rows_next.
  pose proof PreH11 as Hwf_rows.
  unfold rows_well_formed_149 in Hwf_rows.
  destruct Hwf_rows as [_ [_ Hwf_rows]].
  specialize (Hwf_rows i).
  assert (0 <= i < lst_size_pre) by lia.
  specialize (Hwf_rows H).
  destruct Hwf_rows as [Hrow [_ _]].
  unfold row_payload_z_149 in Hrow.
  rewrite <- Hrow.
  assert (Hlen_row :
            Zlength (Znth i rows nil) =
            string_length (row_payload_z_149 (Znth i rows nil)) + 1).
  {
    unfold row_payload_z_149.
    rewrite Hrow.
    unfold c_string.
    rewrite Zlength_app.
    simpl.
    lia.
  }
  rewrite <- Hlen_row.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst_pre i lst_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  split_pure_spatial.
  - cancel (CharPtrArray2.full lst_pre lst_size_pre rows).
    cancel (PtrArray.seg data 0 (output_size + 1) (app output_ptrs_2 (cons row_ptr nil))).
    cancel (PtrArray.undef_seg data (output_size + 1) lst_size_pre).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
  - split_pures.
    + lia.
    + lia.
    + rewrite Zlength_app. simpl. lia.
    + rewrite Zlength_app. simpl. lia.
    + exact PreH9.
    + exact PreH10.
    + exact PreH8.
    + exact PreH11.
    + exact PreH12.
    + destruct PreH14 as [_ Hstate]. exact Hstate.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_6 : sorted_list_sum_entail_wit_6.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (store_string row_ptr (row_payload_z_149 (Znth i rows nil))).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
    cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (((lst_pre + (i * sizeof(PTR))) # Ptr |-> row_ptr)).
    cancel (PtrArray.seg data 0 output_size output_ptrs_2).
    cancel (PtrArray.undef_seg data output_size lst_size_pre).
  - split_pures; try assumption.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_7 : sorted_list_sum_entail_wit_7.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  pose proof PreH10 as Hwf_rows.
  unfold rows_well_formed_149 in Hwf_rows.
  destruct Hwf_rows as [_ [_ Hwf_rows]].
  specialize (Hwf_rows i).
  assert (0 <= i < lst_size_pre) by lia.
  specialize (Hwf_rows H).
  destruct Hwf_rows as [Hrow [_ _]].
  unfold row_payload_z_149 in Hrow.
  rewrite <- Hrow.
  assert (Hlen_row :
            Zlength (Znth i rows nil) =
            string_length (row_payload_z_149 (Znth i rows nil)) + 1).
  {
    unfold row_payload_z_149.
    rewrite Hrow.
    unfold c_string.
    rewrite Zlength_app.
    simpl.
    lia.
  }
  rewrite <- Hlen_row.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst_pre i lst_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  split_pure_spatial.
  - cancel (CharPtrArray2.full lst_pre lst_size_pre rows).
    cancel (PtrArray.seg data 0 output_size output_ptrs_2).
    cancel (PtrArray.undef_seg data output_size lst_size_pre).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
  - split_pures.
    + exact PreH1.
    + lia.
    + exact PreH5.
    + exact PreH6.
    + exact PreH8.
    + exact PreH9.
    + exact PreH7.
    + exact PreH10.
    + exact PreH11.
    + exact PreH13.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_9 : sorted_list_sum_entail_wit_9.
Proof.
  pre_process.
  pose proof PreH14 as Hwf_rows.
  unfold rows_well_formed_149 in Hwf_rows.
  destruct Hwf_rows as [Hrows_len _].
  assert (i = lst_size_pre) by lia.
  subst i.
  Exists sorted_ptrs_2.
  Exists sorted_rows_2.
  Exists output_rows.
  split_pure_spatial.
  - cancel (PtrArray.seg data 0 output_size sorted_ptrs_2).
    cancel (PtrArray.undef_seg data output_size lst_size_pre).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
    cancel (CharPtrArray2.full lst_pre lst_size_pre rows).
  - split_pures.
    + exact PreH8.
    + lia.
    + exact PreH10.
    + unfold rows_length in PreH1. exact PreH1.
    + unfold ptrs_length in PreH2. exact PreH2.
    + exact PreH12.
    + exact PreH13.
    + exact PreH14.
    + exact PreH15.
    + exact PreH16.
    + exact PreH3.
    + exact PreH4.
    + exact PreH13.
Qed.

Lemma proof_of_sorted_list_sum_return_wit_1 : sorted_list_sum_return_wit_1.
Proof.
  pre_process.
  Exists sorted_ptrs.
  Exists sorted_rows.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2)).
    cancel (CharPtrArray2.full lst_pre lst_size_pre rows).
    cancel (PtrArray.seg data_2 0 output_size_2 sorted_ptrs).
    cancel (PtrArray.undef_seg data_2 output_size_2 lst_size_pre).
  - split_pures.
    + exact PreH6.
    + exact PreH7.
    + exact PreH1.
    + exact PreH2.
    + exact PreH4.
    + exact PreH5.
    + unfold problem_149_spec_z_of_sorted_prefix in PreH13.
      eapply PreH13; eauto.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_5_pure_split_goal_1 : sorted_list_sum_partial_solve_wit_5_pure_split_goal_1.
Proof.
  pre_process.
  pose proof PreH18 as Hwf_rows.
  unfold rows_well_formed_149 in Hwf_rows.
  lia.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_5_pure_split_goal_2 : sorted_list_sum_partial_solve_wit_5_pure_split_goal_2.
Proof.
  pre_process.
  pose proof PreH18 as Hwf_rows.
  unfold rows_well_formed_149 in Hwf_rows.
  destruct Hwf_rows as [Hrows_len _].
  assert (i = lst_size_pre) by lia.
  subst i.
  unfold filter_even_state_149 in PreH20.
  unfold rows_length.
  destruct PreH20 as [_ Hstate].
  rewrite Hstate.
  exact PreH14.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_5_pure_split_goal_3 : sorted_list_sum_partial_solve_wit_5_pure_split_goal_3.
Proof.
  pre_process.
  unfold ptrs_length.
  exact PreH15.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_5_pure : sorted_list_sum_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&( "output_size" )) # Int |-> output_size)).
    cancel (((&( "lst_size" )) # Int |-> lst_size_pre)).
    cancel (((&( "lst" )) # Ptr |-> lst_pre)).
    cancel (((&( "out" )) # Ptr |-> out)).
    cancel (((&( "data" )) # Ptr |-> data)).
    cancel (((&( "cur" )) # Ptr |-> cur)).
    cancel (((&( "len" )) # Int |-> len)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
    cancel (CharPtrArray2.full lst_pre lst_size_pre rows).
    cancel (PtrArray.seg data 0 output_size output_ptrs).
    cancel (PtrArray.undef_seg data output_size lst_size_pre).
  - split_pures.
    + eapply proof_of_sorted_list_sum_partial_solve_wit_5_pure_split_goal_1; eauto.
    + eapply proof_of_sorted_list_sum_partial_solve_wit_5_pure_split_goal_2; eauto.
    + eapply proof_of_sorted_list_sum_partial_solve_wit_5_pure_split_goal_3; eauto.
Qed.
