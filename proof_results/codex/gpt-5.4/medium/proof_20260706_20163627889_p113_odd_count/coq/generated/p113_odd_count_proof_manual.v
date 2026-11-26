Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Lia.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260706_20163627889_p113_odd_count Require Import p113_odd_count_goal.
From SimpleC.EE.CAV.proof_20260706_20163627889_p113_odd_count Require Import p113_odd_count_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p113_odd_count.
Local Open Scope sac.

Lemma proof_of_odd_count_safety_wit_25_split_goal_1 : odd_count_safety_wit_25_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_odd_count_safety_wit_25_split_goal_2 : odd_count_safety_wit_25_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  subst retval.
  assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
  lia.
Qed.

Lemma proof_of_odd_count_safety_wit_25 : odd_count_safety_wit_25.
Proof.
  left.
  pre_process.
  split; unfold coq_prop.
  - subst retval.
    assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
    lia.
  - subst retval.
    assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
    lia.
Qed.

Lemma proof_of_odd_count_safety_wit_26_split_goal_1 : odd_count_safety_wit_26_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_odd_count_safety_wit_26_split_goal_2 : odd_count_safety_wit_26_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  subst retval.
  assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
  lia.
Qed.

Lemma proof_of_odd_count_safety_wit_26 : odd_count_safety_wit_26.
Proof.
  left.
  pre_process.
  split; unfold coq_prop.
  - subst retval.
    assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
    lia.
  - subst retval.
    assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
    lia.
Qed.

Lemma proof_of_odd_count_safety_wit_27_split_goal_1 : odd_count_safety_wit_27_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_odd_count_safety_wit_27_split_goal_2 : odd_count_safety_wit_27_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  subst retval.
  assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
  lia.
Qed.

Lemma proof_of_odd_count_safety_wit_27 : odd_count_safety_wit_27.
Proof.
  left.
  pre_process.
  split; unfold coq_prop.
  - subst retval.
    assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
    lia.
  - subst retval.
    assert (0 <= Zlength (decimal_digits_113 sum)) by apply Zlength_nonneg.
    lia.
Qed.

Lemma proof_of_odd_count_safety_wit_40_split_goal_1 : odd_count_safety_wit_40_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  rewrite template_len_113_value in *.
  assert (0 <= t) by lia.
  lia.
Qed.

Lemma proof_of_odd_count_safety_wit_40_split_goal_2 : odd_count_safety_wit_40_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_odd_count_safety_wit_40 : odd_count_safety_wit_40.
Proof.
  left.
  pre_process.
  split; unfold coq_prop.
  - rewrite template_len_113_value in *.
    assert (0 <= t) by lia.
    lia.
  - rewrite template_len_113_value in *.
    assert (0 <= t) by lia.
    lia.
Qed.

Lemma proof_of_odd_count_entail_wit_1 : odd_count_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  sep_apply PtrArray.undef_full_to_undef_seg.
  rewrite (PtrArray.seg_empty retval_2 0 0).
  sep_apply_l_atomic (GlobalStrings_split LitMap template_literal_113).
  split_pure_spatial.
  - sep_apply_r_atomic odd_count_rows_heap_113_nil.
    replace (LitMap template_literal_113 + 0 * sizeof (CHAR))
      with (LitMap template_literal_113) by lia.
    replace
      (LitMap "the number of odd elements in the string i of the input."%string +
       0 * sizeof (CHAR))
      with (LitMap template_literal_113)
      by (unfold template_literal_113; lia).
    cancel.
    cancel.
  - split_pures;
      dump_pre_spatial;
      try reflexivity;
      try apply odd_count_state_113_initial;
      try exact PreH4;
      try exact PreH3;
      try exact PreH2;
      try exact PreH6;
      try exact PreH7;
      try exact PreH8;
      try exact PreH9;
      try (unfold template_literal_113; reflexivity);
      try (unfold template_literal_113; lia);
      try (rewrite template_len_113_value; lia);
      lia.
Qed.

Lemma proof_of_odd_count_entail_wit_2 : odd_count_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst_pre i lst_size_pre rows).
  - split; lia.
  - Exists output_ptrs_2.
    Intros row_ptr.
    Exists row_ptr.
    Exists output_rows_2.
    pose proof (rows_well_formed_113_row rows lst_size_pre i PreH20 (conj PreH2 PreH1))
      as Hrow.
    destruct Hrow as [Hcstr [Hvalid [Hascii [Hlt Hlen]]]].
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    unfold store_string.
    rewrite Hcstr.
    rewrite c_string_Zlength_113.
    entailer!;
      try eauto;
      try lia.
    + unfold row_at_113, nil_z_113 in *.
      apply valid_string_std_113.
      * exact Hvalid.
      * exact Hascii.
Qed.

Lemma proof_of_odd_count_entail_wit_3 : odd_count_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial. apply odd_digit_count_prefix_113_zero.
Qed.

Lemma proof_of_odd_count_entail_wit_4_1 : odd_count_entail_wit_4_1.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  pose proof (row_payload_ascii_std_113 rows lst_size_pre i j PreH25 (conj PreH7 PreH8))
    as Hascii; rewrite PreH9 in Hascii; try lia.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.undef_full numbuf 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      rewrite odd_digit_count_prefix_step_113 by (rewrite PreH9; lia).
      rewrite PreH10.
      rewrite (is_odd_digit_z_113_true_mod
                 (Znth j (c_string (row_payload_z_113 (row_at_113 i rows))) 0))
        by lia.
      lia.
Qed.

Lemma proof_of_odd_count_entail_wit_4_2 : odd_count_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  pose proof (row_payload_ascii_std_113 rows lst_size_pre i j PreH24 (conj PreH6 PreH7))
    as Hascii; rewrite PreH8 in Hascii; try lia.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.undef_full numbuf 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      rewrite odd_digit_count_prefix_step_113 by (rewrite PreH8; lia).
      rewrite PreH9.
      rewrite (is_odd_digit_z_113_false_gt
                 (Znth j (c_string (row_payload_z_113 (row_at_113 i rows))) 0))
        by lia.
      lia.
Qed.

Lemma proof_of_odd_count_entail_wit_4_3 : odd_count_entail_wit_4_3.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  pose proof (row_payload_ascii_std_113 rows lst_size_pre i j PreH23 (conj PreH5 PreH6))
    as Hascii; rewrite PreH7 in Hascii; try lia.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.undef_full numbuf 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      rewrite odd_digit_count_prefix_step_113 by (rewrite PreH7; lia).
      rewrite PreH8.
      rewrite (is_odd_digit_z_113_false_lt
                 (Znth j (c_string (row_payload_z_113 (row_at_113 i rows))) 0))
        by lia.
      lia.
Qed.

Lemma proof_of_odd_count_entail_wit_4_4 : odd_count_entail_wit_4_4.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  pose proof (row_payload_ascii_std_113 rows lst_size_pre i j PreH25 (conj PreH7 PreH8))
    as Hascii; rewrite PreH9 in Hascii; try lia.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.undef_full numbuf 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      rewrite odd_digit_count_prefix_step_113 by (rewrite PreH9; lia).
      rewrite PreH10.
      rewrite (is_odd_digit_z_113_false_even_digit
                 (Znth j (c_string (row_payload_z_113 (row_at_113 i rows))) 0))
        by lia.
      lia.
Qed.

Lemma proof_of_odd_count_entail_wit_5 : odd_count_entail_wit_5.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.undef_full numbuf 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      assert (Hj : j = string_length (row_payload_z_113 (row_at_113 i rows))) by lia.
      rewrite Hj in PreH7.
      rewrite odd_digit_count_prefix_full_113 in PreH7 by reflexivity.
      exact PreH7.
    + dump_pre_spatial.
      apply PreH23.
      split; lia.
Qed.

Lemma proof_of_odd_count_entail_wit_6 : odd_count_entail_wit_6.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (56 + 4 * (retval - 1) + 1)).
  rewrite (CharArray.seg_to_full retval_2 0 0 (@nil Z)).
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.full numbuf retval (decimal_digits_113 sum)).
    cancel (CharArray.full (numbuf + retval * sizeof (CHAR)) 1 (0 :: nil)).
    cancel (CharArray.undef_seg numbuf (retval + 1) 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial. rewrite template_len_113_value. lia.
    + dump_pre_spatial.
      rewrite odd_count_row_Zlength_113.
      rewrite PreH9.
      rewrite PreH4.
      lia.
    + dump_pre_spatial.
      unfold template_fill_state_113, template_prefix_payload_113.
      simpl.
      split; [rewrite template_len_113_value; lia|].
      split; reflexivity.
Qed.

Lemma proof_of_odd_count_entail_wit_7 : odd_count_entail_wit_7.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists out_l_2.
  sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_seg row_out k (k + numlen) (outlen + 1)).
  sep_apply_l_atomic (CharArray.undef_seg_to_undef_full row_out k (k + numlen)).
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.full numbuf numlen (decimal_digits_113 sum)).
    cancel (CharArray.full (numbuf + numlen * sizeof (CHAR)) 1 (0 :: nil)).
    cancel (CharArray.undef_seg numbuf (numlen + 1) 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      apply decimal_digits_113_all_ascii.
      rewrite PreH8.
      apply odd_digit_count_row_113_nonneg.
Qed.

Lemma proof_of_odd_count_entail_wit_8_1 : odd_count_entail_wit_8_1.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists (out_l_2 ++ decimal_digits_113 sum).
  sep_apply_l_atomic (CharArray.full_merge_to_full row_out k (k + numlen) out_l_2 (decimal_digits_113 sum)).
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.full numbuf numlen (decimal_digits_113 sum)).
    cancel (CharArray.full (numbuf + numlen * sizeof (CHAR)) 1 (0 :: nil)).
    cancel (CharArray.undef_seg numbuf (numlen + 1) 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      eapply template_literal_i_step_113; eauto.
      split; lia.
    + dump_pre_spatial.
      eapply template_literal_i_room_113; eauto.
      split; lia.
Qed.

Lemma proof_of_odd_count_entail_wit_8_2 : odd_count_entail_wit_8_2.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists (out_l_2 ++ [signed_last_nbits
    (Znth t (StringToList template_literal_113 (StringLength template_literal_113 + 1)) 0) 8]).
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows).
    cancel (store_string row_ptr (row_payload_z_113 (row_at_113 i rows))).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i lst_size_pre).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.full numbuf numlen (decimal_digits_113 sum)).
    cancel (CharArray.full (numbuf + numlen * sizeof (CHAR)) 1 (0 :: nil)).
    cancel (CharArray.undef_seg numbuf (numlen + 1) 32).
    cancel (CharArray.full row_out (k + 1)
              (out_l_2 ++
               [signed_last_nbits
                  (Znth t (StringToList template_literal_113 (StringLength template_literal_113 + 1)) 0) 8])).
    cancel (CharArray.undef_seg row_out (k + 1) (outlen + 1)).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      eapply template_literal_non_i_step_113; eauto.
      split; lia.
    + dump_pre_spatial.
      eapply template_literal_char_ascii_113.
      split; lia.
Qed.

Lemma proof_of_odd_count_entail_wit_9 : odd_count_entail_wit_9.
Proof.
  pre_process.
  Exists (output_ptrs_2 ++ [row_out]).
  Exists (output_rows_2 ++ [odd_count_row_113 (row_at_113 i rows)]).
  assert (Hstate_len : Zlength output_ptrs_2 = i).
  { eapply odd_count_state_113_Zlength; eauto. }
  assert (Hrow_done :
    out_l ++ [0] = odd_count_row_113 (row_at_113 i rows) /\
    k + 1 = Zlength (odd_count_row_113 (row_at_113 i rows))).
  { eapply odd_count_row_complete_113; eauto. }
  destruct Hrow_done as [Hrow_done Hrow_len].
  rewrite Hrow_done, Hrow_len.
  rewrite replace_Znth_Znth by lia.
  sep_apply (CharPtrArray2.missing_i_merge_to_full lst_pre i lst_size_pre row_ptr rows (row_at_113 i rows));
    try lia.
  sep_apply_l_atomic (odd_count_rows_heap_113_snoc output_ptrs_2 output_rows_2 row_out
                        (odd_count_row_113 (row_at_113 i rows)) Hstate_len).
  sep_apply_l_atomic (CharArray.full_merge_to_full numbuf numlen (numlen + 1)
                        (decimal_digits_113 sum) (0 :: nil)).
  sep_apply_l_atomic (CharArray.full_to_undef_full numbuf (numlen + 1)
                        (decimal_digits_113 sum ++ 0 :: nil)).
  sep_apply_l_atomic (CharArray.undef_full_merge_to_undef_full numbuf (numlen + 1) 32).
  split_pure_spatial.
  - cancel (CharPtrArray2.full lst_pre lst_size_pre rows).
    cancel (PtrArray.seg data 0 (i + 1) (output_ptrs_2 ++ row_out :: nil)).
    cancel (PtrArray.undef_seg data (i + 1) lst_size_pre).
    cancel (odd_count_rows_heap_113 (output_ptrs_2 ++ row_out :: nil)
              (output_rows_2 ++ odd_count_row_113 (row_at_113 i rows) :: nil)).
    cancel (CharArray.undef_full numbuf 32).
    cancel (GlobalStrings_missing LitMap (template_literal_113 :: nil)).
    cancel (store_stringLit tpl_v template_literal_113).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      eapply odd_count_state_113_snoc; eauto.
      split; lia.
    + dump_pre_spatial.
      rewrite Zlength_app. simpl. rewrite Hstate_len. lia.
Qed.

Lemma proof_of_odd_count_return_wit_1 : odd_count_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  Exists numbuf.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists data_2.
  sep_apply_l_atomic (GlobalStrings_merge LitMap template_literal_113).
  rewrite PtrArray.undef_seg_empty.
  split_pure_spatial.
  - cancel (CharPtrArray2.full lst_pre lst_size_pre rows).
    cancel (PtrArray.seg data_2 0 lst_size_pre output_ptrs_2).
    cancel (odd_count_rows_heap_113 output_ptrs_2 output_rows_2).
    cancel (CharArray.undef_full numbuf 32).
    cancel (GlobalStrings LitMap).
  - split_pures;
      try (dump_pre_spatial; eauto; lia).
    + dump_pre_spatial.
      rewrite (odd_count_state_113_Zlength rows lst_size_pre output_rows_2 PreH24).
      reflexivity.
    + dump_pre_spatial.
      apply odd_count_rows_spec_113.
      exact PreH20.
Qed.
