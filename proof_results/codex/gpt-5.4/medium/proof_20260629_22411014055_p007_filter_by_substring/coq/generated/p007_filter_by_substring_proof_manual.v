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
From SimpleC.EE.CAV.proof_20260629_22411014055_p007_filter_by_substring Require Import p007_filter_by_substring_goal.
From SimpleC.EE.CAV.proof_20260629_22411014055_p007_filter_by_substring Require Import p007_filter_by_substring_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p007_filter_by_substring.
Local Open Scope sac.

Lemma proof_of_filter_by_substring_entail_wit_1 : filter_by_substring_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil (@list Z)).
  sep_apply PtrArray.undef_full_to_undef_seg.
  rewrite (PtrArray.seg_empty retval_2 0 0).
  unfold store_string.
  split_pure_spatial.
  - cancel (PtrArray.undef_seg retval_2 0 strings_size_pre).
    cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (CharArray.full substring_pre (string_length substring_l + 1) (c_string substring_l)).
    entailer!.
  - assert (Hstate0 : filter_substring_state_7 rows substring_l 0 nil).
    {
      unfold filter_substring_state_7.
      split.
      - pose proof PreH6. unfold rows_well_formed_7 in H. destruct H as [Hlen _]. lia.
      - unfold filter_substring_prefix_7.
        change (Z.to_nat 0) with 0%nat.
        simpl.
        reflexivity.
    }
    entailer!.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_2 : filter_by_substring_entail_wit_2.
Proof.
  pre_process.
  assert (0 <= i < strings_size_pre) by lia.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows).
  1: entailer!.
  Intros row_ptr.
  Exists row_ptr.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  split_pure_spatial.
  - unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil))
      (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    entailer!.
    cancel.
  - assert (Hrow :
        Znth i rows nil = c_string (row_payload_z_7 (Znth i rows nil)) /\
        valid_string (row_payload_z_7 (Znth i rows nil)) /\
        string_length (row_payload_z_7 (Znth i rows nil)) < INT_MAX).
    {
      pose proof PreH10. unfold rows_well_formed_7 in H0.
      destruct H0 as [_ Hwf].
      specialize (Hwf i).
      assert (0 <= i < strings_size_pre) by lia.
      specialize (Hwf H0).
      tauto.
    }
    destruct Hrow as [Hrow [Hvalid Hlen]].
    assert (HZlen :
      Zlength (Znth i rows nil) =
      string_length (row_payload_z_7 (Znth i rows nil)) + 1).
    {
      rewrite Hrow.
      unfold c_string.
      rewrite Zlength_app.
      simpl.
      lia.
    }
    entailer!.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_4 : filter_by_substring_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_filter_by_substring_entail_wit_5 : filter_by_substring_entail_wit_5.
Proof.
  pre_process.
  Exists (app output_ptrs_2 (cons row_ptr nil)).
  Exists (app output_rows_2 (cons (Znth i rows nil) nil)).
  unfold store_string.
  split_pure_spatial.
  - rewrite replace_Znth_Znth by lia.
    sep_apply (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil));
      try lia.
    rewrite replace_Znth_Znth by lia.
    cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (PtrArray.undef_seg data (output_size + 1) strings_size_pre).
    cancel (store_string substring_pre substring_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app. simpl. rewrite PreH7. lia.
    + dump_pre_spatial.
      rewrite Zlength_app. simpl. rewrite PreH8. lia.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial.
      unfold filter_substring_state_7 in *.
      destruct PreH16 as [Hrange Hstate].
      split.
      * pose proof PreH12. unfold rows_well_formed_7 in H. destruct H as [Hlen _]. lia.
      * unfold filter_substring_prefix_7 in *.
        rewrite Hstate.
        assert (Hstep :
          firstn (Z.to_nat (i + 1)) rows =
          firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
        {
          rewrite (firstn_skipSn nil (Z.to_nat i) rows).
          2: {
            pose proof PreH12. unfold rows_well_formed_7 in H. destruct H as [Hlen _].
            rewrite Zlength_correct in Hlen. lia.
          }
          replace (S (Z.to_nat i)) with (Z.to_nat (i + 1)) by lia.
          reflexivity.
        }
        rewrite Hstep.
        simpl.
        rewrite PreH17.
        reflexivity.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_6 : filter_by_substring_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_filter_by_substring_entail_wit_7 : filter_by_substring_entail_wit_7.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  split_pure_spatial.
  - rewrite replace_Znth_Znth by lia.
    sep_apply (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil));
      try lia.
    rewrite replace_Znth_Znth by lia.
    cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (PtrArray.seg data 0 output_size output_ptrs_2).
    cancel (PtrArray.undef_seg data output_size strings_size_pre).
    cancel (store_string substring_pre substring_l).
  - split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial.
      unfold filter_substring_state_7 in *.
      destruct PreH14 as [Hrange Hstate].
      split.
      * pose proof PreH10. unfold rows_well_formed_7 in H. destruct H as [Hlen _]. lia.
      * unfold filter_substring_prefix_7 in *.
        rewrite Hstate.
        assert (Hstep :
          firstn (Z.to_nat (i + 1)) rows =
          firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
        {
          rewrite (firstn_skipSn nil (Z.to_nat i) rows).
          2: {
            pose proof PreH10. unfold rows_well_formed_7 in H. destruct H as [Hlen _].
            rewrite Zlength_correct in Hlen. lia.
          }
          replace (S (Z.to_nat i)) with (Z.to_nat (i + 1)) by lia.
          reflexivity.
        }
        rewrite Hstep.
        simpl.
        rewrite PreH15.
        reflexivity.
Qed.

Lemma proof_of_filter_by_substring_return_wit_1 : filter_by_substring_return_wit_1.
Proof.
  pre_process.
  Exists data_2.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists output_size_2.
  unfold store_string.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (PtrArray.seg data_2 0 output_size_2 output_ptrs_2).
    cancel (PtrArray.undef_seg data_2 output_size_2 strings_size_pre).
  - split_pures.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial.
      assert (Hi : i = strings_size_pre) by lia.
      subst i.
      unfold filter_substring_state_7 in PreH14.
      destruct PreH14 as [_ Hstate].
      unfold problem_7_spec_z, problem_7_spec.
      rewrite Hstate.
      unfold filter_substring_prefix_7.
      pose proof PreH10 as Hwf.
      unfold rows_well_formed_7 in Hwf.
      destruct Hwf as [Hlen _].
      rewrite <- Hlen.
      rewrite firstn_all.
      reflexivity.
Qed.
