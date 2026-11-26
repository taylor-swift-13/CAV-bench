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
From SimpleC.EE.CAV.verify_20260710_06031522513_p101_words_string Require Import p101_words_string_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Lia.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p101_words_string.
Local Open Scope sac.

Lemma proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Proof.
  right.
  pre_process.
  subst retval.
  Exists (@nil (list Z)).
  split_pure_spatial.
  - sep_apply words_rows_heap_101_nil.
    entailer!.
  - entailer!.
    + apply split_scan_state_101_initial.
    + pose proof (string_length_nonneg str_l). lia.
    + apply string_length_nonneg.
Qed.

Lemma proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Proof.
  pre_process.
  unfold store_string.
  sep_apply CharArray.undef_full_to_undef_seg.
  replace (start + 0) with start by lia.
  rewrite word_payload_101_empty.
  Right.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite (CharArray.full_empty retval 0).
    entailer!.
  - assert (Hrange : 0 <= start < i).
    {
      unfold split_scan_state_101 in PreH20.
      destruct PreH20 as [_ [_ [[_ Hbad] | [Hrange _]]]]; lia.
    }
    entailer!; lia.
Qed.

Lemma proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Proof.
  pre_process.
  unfold store_string.
  sep_apply CharArray.undef_full_to_undef_seg.
  replace (start + 0) with start by lia.
  rewrite word_payload_101_empty.
  Left.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite (CharArray.full_empty retval 0).
    entailer!.
  - assert (Hrange : 0 <= start < i).
    {
      unfold split_scan_state_101 in PreH21.
      destruct PreH21 as [_ [_ [[_ Hbad] | [Hrange _]]]]; lia.
    }
    entailer!; lia.
Qed.

Lemma proof_of_words_string_entail_wit_3_1 : words_string_entail_wit_3_1.
Proof.
  pre_process.
  unfold store_string.
  pose proof PreH23 as Hscan.
  destruct Hscan as [[_ Hi] [_ _]].
  assert (Hprefix : start + k < i).
  {
    rewrite PreH10 in PreH2.
    lia.
  }
  assert (Hstep : start + k < string_length str_l).
  {
    eapply Z.lt_le_trans.
    - exact Hprefix.
    - exact Hi.
  }
  pose proof (word_payload_101_step_offset_c_string str_l start k PreH5 PreH3 Hstep)
    as Hpayload.
  rewrite Hpayload.
  Left.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - entailer!.
  - entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_3_2 : words_string_entail_wit_3_2.
Proof.
  pre_process.
  unfold store_string.
  pose proof PreH23 as Hscan.
  destruct Hscan as [[_ Hi] [_ _]].
  assert (Hprefix : start + k < i).
  {
    rewrite PreH10 in PreH2.
    lia.
  }
  assert (Hstep : start + k < string_length str_l).
  {
    eapply Z.lt_le_trans.
    - exact Hprefix.
    - exact Hi.
  }
  pose proof (word_payload_101_step_offset_c_string str_l start k PreH5 PreH3 Hstep)
    as Hpayload.
  rewrite Hpayload.
  Right.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - entailer!.
  - entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_4_1 : words_string_entail_wit_4_1.
Proof.
  right.
  pre_process.
  pose proof PreH24 as Hscan.
  destruct Hscan as [[Hi0 Hi] [_ _]].
  assert (Hklen : k = len) by lia.
  subst k.
  Exists (output_rows_2 ++ [word_row_101 str_l start i]).
  rewrite word_row_101_unfold.
  assert (Hbounds : 0 <= start <= i) by lia.
  assert (Hpayload_len : Zlength (word_payload_101 str_l start i) = i - start).
  {
    apply Zlength_word_payload_101.
    - exact Hbounds.
    - exact Hi.
  }
  replace (len + 1) with (Zlength (word_payload_101 str_l start i ++ [0])).
  2:{
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Hpayload_len.
    lia.
  }
  replace (start + len) with i by lia.
  split_pure_spatial.
  - rewrite (logic_equiv_sepcon_comm
      (CharArray.full w (Zlength (word_payload_101 str_l start i ++ [0]))
        (word_payload_101 str_l start i ++ [0]))
      (words_rows_heap_101 output_ptrs_2 output_rows_2)).
    sep_apply (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w
      (word_payload_101 str_l start i ++ [0])).
    + entailer!.
    + exact PreH20.
  - assert (Hi_lt : i < Zlength str_l).
    {
      apply c_string_nonzero_index_lt; try assumption.
      rewrite <- PreH17, PreH18.
      discriminate.
    }
    assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
    {
      assert (Hch44 : Znth i (c_string str_l) 0 = 44).
      {
        transitivity ch0.
        - symmetry.
          exact PreH17.
        - exact PreH18.
      }
      apply is_delim_z_101_true_44.
      - split; [exact Hi0 | exact Hi_lt].
      - exact Hch44.
    }
    assert (Hin : i < n).
    {
      rewrite PreH12.
      exact Hi_lt.
    }
    entailer!.
    + apply split_scan_state_101_step_delim_nonempty; try assumption; try lia.
    + repeat rewrite Zlength_app.
      repeat rewrite Zlength_cons.
      repeat rewrite Zlength_nil.
      rewrite PreH20.
      lia.
    + repeat rewrite Zlength_app.
      repeat rewrite Zlength_cons.
      repeat rewrite Zlength_nil.
      rewrite PreH19.
      lia.
Qed.

Lemma proof_of_words_string_entail_wit_4_2 : words_string_entail_wit_4_2.
Proof.
  right.
  pre_process.
  pose proof PreH24 as Hscan.
  destruct Hscan as [[Hi0 Hi] [_ _]].
  assert (Hklen : k = len) by lia.
  subst k.
  Exists (output_rows_2 ++ [word_row_101 str_l start i]).
  rewrite word_row_101_unfold.
  assert (Hbounds : 0 <= start <= i) by lia.
  assert (Hpayload_len : Zlength (word_payload_101 str_l start i) = i - start).
  {
    apply Zlength_word_payload_101.
    - exact Hbounds.
    - exact Hi.
  }
  replace (len + 1) with (Zlength (word_payload_101 str_l start i ++ [0])).
  2:{
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Hpayload_len.
    lia.
  }
  replace (start + len) with i by lia.
  split_pure_spatial.
  - rewrite (logic_equiv_sepcon_comm
      (CharArray.full w (Zlength (word_payload_101 str_l start i ++ [0]))
        (word_payload_101 str_l start i ++ [0]))
      (words_rows_heap_101 output_ptrs_2 output_rows_2)).
    sep_apply (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w
      (word_payload_101 str_l start i ++ [0])).
    + entailer!.
    + exact PreH20.
  - assert (Hi_lt : i < Zlength str_l).
    {
      apply c_string_nonzero_index_lt; try assumption.
      rewrite <- PreH17, PreH18.
      discriminate.
    }
    assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
    {
      assert (Hch32 : Znth i (c_string str_l) 0 = 32).
      {
        transitivity ch0.
        - symmetry.
          exact PreH17.
        - exact PreH18.
      }
      apply is_delim_z_101_true_32.
      - split; [exact Hi0 | exact Hi_lt].
      - exact Hch32.
    }
    assert (Hin : i < n).
    {
      rewrite PreH12.
      exact Hi_lt.
    }
    entailer!.
    + apply split_scan_state_101_step_delim_nonempty; try assumption; try lia.
    + repeat rewrite Zlength_app.
      repeat rewrite Zlength_cons.
      repeat rewrite Zlength_nil.
      rewrite PreH20.
      lia.
    + repeat rewrite Zlength_app.
      repeat rewrite Zlength_cons.
      repeat rewrite Zlength_nil.
      rewrite PreH19.
      lia.
Qed.

Lemma proof_of_words_string_entail_wit_4_3 : words_string_entail_wit_4_3.
Proof.
  right.
  pre_process.
  assert (Hstart : start = -1).
  {
    unfold split_scan_state_101 in PreH19.
    destruct PreH19 as [_ [_ [[_ Hs] | [Hs _]]]]; lia.
  }
  subst start.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (words_rows_heap_101 output_ptrs_2 output_rows_2).
  - assert (Hi_lt : i < Zlength str_l).
    { unfold string_length in PreH10. lia. }
    assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
    { apply is_delim_z_101_true_32; try assumption; lia. }
    entailer!.
    apply split_scan_state_101_step_delim_empty; try assumption; lia.
Qed.

Lemma proof_of_words_string_entail_wit_4_4 : words_string_entail_wit_4_4.
Proof.
  right.
  pre_process.
  assert (Hstart : start = -1).
  {
    unfold split_scan_state_101 in PreH20.
    destruct PreH20 as [_ [_ [[_ Hs] | [Hs _]]]]; lia.
  }
  subst start.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (words_rows_heap_101 output_ptrs_2 output_rows_2).
  - assert (Hi_lt : i < Zlength str_l).
    { unfold string_length in PreH11. lia. }
    assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
    { apply is_delim_z_101_true_44; try assumption; lia. }
    entailer!.
    apply split_scan_state_101_step_delim_empty; try assumption; lia.
Qed.

Lemma proof_of_words_string_entail_wit_4_5 : words_string_entail_wit_4_5.
Proof.
  right.
  pre_process.
  assert (Hstart : start = -1).
  {
    unfold split_scan_state_101 in PreH20.
    destruct PreH20 as [_ [_ [[_ Hs] | [Hs _]]]]; lia.
  }
  subst start.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (words_rows_heap_101 output_ptrs_2 output_rows_2).
  - assert (Hi_lt : i < Zlength str_l).
    { unfold string_length in PreH11. lia. }
    assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = false).
    { apply is_delim_z_101_false_from_neq; try assumption; lia. }
    entailer!.
    apply split_scan_state_101_step_nondelim_start; try assumption; lia.
Qed.

Lemma proof_of_words_string_entail_wit_4_6 : words_string_entail_wit_4_6.
Proof.
  right.
  pre_process.
  assert (Hrange : 0 <= start < i).
  {
    unfold split_scan_state_101 in PreH20.
    destruct PreH20 as [_ [_ [[_ Hs] | [Hs _]]]]; lia.
  }
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (words_rows_heap_101 output_ptrs_2 output_rows_2).
  - assert (Hi_lt : i < Zlength str_l).
    { unfold string_length in PreH11. lia. }
    assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = false).
    { apply is_delim_z_101_false_from_neq; try assumption; lia. }
    entailer!.
    apply split_scan_state_101_step_nondelim_continue; try assumption; try exact Hrange; lia.
Qed.

Lemma proof_of_words_string_entail_wit_5 : words_string_entail_wit_5.
Proof.
  right.
  pre_process.
  assert (Hi : i = n) by lia.
  assert (Hrange : 0 <= start < n).
  {
    unfold split_scan_state_101 in PreH19.
    destruct PreH19 as [_ [_ [[_ Hs] | [Hs _]]]]; lia.
  }
  subst i.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (CharArray.undef_full retval (n - start + 1)).
    cancel (words_rows_heap_101 output_ptrs_2 output_rows_2).
  - entailer!.
    replace (start + 0) with start by lia.
    rewrite word_payload_101_empty.
    reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_6 : words_string_entail_wit_6.
Proof.
  right.
  pre_process.
  assert (Hstep : start + k < Zlength str_l).
  {
    unfold string_length in PreH11.
    lia.
  }
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (words_rows_heap_101 output_ptrs_2 output_rows_2).
  - entailer!.
    rewrite (word_payload_101_step_offset_c_string str_l start k PreH5 PreH3 Hstep).
    reflexivity.
Qed.

Lemma proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Proof.
  right.
  pre_process.
  assert (Hklen : k = len) by lia.
  assert (Hbounds_n : 0 <= start <= n).
  {
    unfold string_length in PreH12.
    lia.
  }
  assert (Hn_len : n <= Zlength str_l).
  {
    unfold string_length in PreH12.
    lia.
  }
  assert (Hrange : 0 <= start < Zlength str_l).
  {
    unfold string_length in PreH12.
    lia.
  }
  subst k.
  Exists (output_ptrs_2 ++ [w]).
  Exists (output_rows_2 ++ [word_row_101 str_l start n]).
  split_pure_spatial.
  - rewrite word_row_101_unfold.
    replace (len + 1) with (Zlength (word_payload_101 str_l start n ++ [0])).
    2:{
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite (Zlength_word_payload_101 str_l start n Hbounds_n Hn_len).
      lia.
    }
    replace (start + len) with n by lia.
    cancel.
    rewrite (logic_equiv_sepcon_comm
      (CharArray.full w (Zlength (word_payload_101 str_l start n ++ [0]))
        (word_payload_101 str_l start n ++ [0]))
      (words_rows_heap_101 output_ptrs_2 output_rows_2)).
    sep_apply (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w
      (word_payload_101 str_l start n ++ [0])).
    2:{ exact PreH18. }
    rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH17, PreH12.
    change (Z.succ 0) with 1.
    cancel.
    entailer!.
  - entailer!.
    + pose proof PreH22 as Hfinal.
      unfold string_length in PreH12.
      rewrite PreH12.
      rewrite PreH12 in Hfinal.
      rewrite (split_scan_state_101_final_nonempty str_l start output_rows_2 Hfinal Hrange).
      apply problem_101_spec_z_words_output_rows_101.
      exact PreH20.
    + repeat rewrite Zlength_app.
      repeat rewrite Zlength_cons.
      repeat rewrite Zlength_nil.
      rewrite PreH18.
      reflexivity.
    + repeat rewrite Zlength_app.
      repeat rewrite Zlength_cons.
      repeat rewrite Zlength_nil.
      rewrite <- PreH17.
      rewrite <- PreH12.
      lia.
    + repeat rewrite Zlength_app.
      repeat rewrite Zlength_cons.
      repeat rewrite Zlength_nil.
      rewrite PreH17.
      lia.
Qed.

Lemma proof_of_words_string_return_wit_2 : words_string_return_wit_2.
Proof.
  right.
  pre_process.
  assert (Hi : i = n) by lia.
  subst i.
  assert (Hstart : start = -1).
  {
    unfold split_scan_state_101 in PreH18.
    destruct PreH18 as [_ [_ [[_ Hs] | [Hs _]]]]; lia.
  }
  subst start.
  pose proof PreH18 as Hfinal.
  unfold string_length in PreH9.
  rewrite PreH9 in Hfinal.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite PreH13, PreH9.
    cancel.
    entailer!.
  - entailer!.
    + rewrite (split_scan_state_101_final_empty str_l output_rows_2 Hfinal).
      apply problem_101_spec_z_words_output_rows_101.
      exact PreH16.
    + rewrite (split_scan_state_101_final_empty str_l output_rows_2 Hfinal).
      apply Zlength_words_output_rows_101_le.
Qed.
