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
From SimpleC.EE.CAV.verify_20260712_23170128419_p125_split_words Require Import p125_split_words_goal.
From SimpleC.EE.CAV.verify_20260712_23170128419_p125_split_words Require Import p125_split_words_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p125_split_words.
Local Open Scope sac.

Ltac assert_current_entailment_as Hname Hent :=
  lazymatch type of Hname with ?Qfun ?mm =>
    lazymatch goal with
    | |- ?Pfun ?mm => assert (Hent : Qfun |-- Pfun)
    end
  end.

Lemma proof_of_write_decimal_safety_wit_4_split_goal_1 : write_decimal_safety_wit_4_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  pose proof (Z.rem_bound_pos tmp 10) as Hrem.
  lia.
Qed.

Lemma proof_of_write_decimal_safety_wit_4_split_goal_2 : write_decimal_safety_wit_4_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  pose proof (Z.rem_bound_pos tmp 10) as Hrem.
  lia.
Qed.

Lemma proof_of_write_decimal_safety_wit_4 : write_decimal_safety_wit_4.
Proof.
  left.
  pre_process_default.
  pose proof (Z.rem_bound_pos tmp 10) as Hrem.
  entailer!.
  all: lia.
Qed.

Lemma proof_of_write_decimal_entail_wit_1_split_goal_1 : write_decimal_entail_wit_1_split_goal_1.
Proof.
  pre_process_default.
  unfold decimal_write_state_125.
  entailer!.
  rewrite Zlength_nil.
  lia.
Qed.

Lemma proof_of_write_decimal_entail_wit_1_split_goal_spatial : write_decimal_entail_wit_1_split_goal_spatial.
Proof.
  pre_process_default.
  replace ((digits_pre - 1) + 1) with digits_pre by lia.
  sep_apply (CharArray.undef_full_split_to_undef_seg buf_pre digits_pre (digits_pre + 1)).
  2: lia.
  sep_apply CharArray.undef_seg_to_undef_full.
  replace (buf_pre + 0 * sizeof(CHAR)) with buf_pre by lia.
  replace (digits_pre - 0) with digits_pre by lia.
  entailer!.
Qed.

Lemma proof_of_write_decimal_entail_wit_1 : write_decimal_entail_wit_1.
Proof.
  right.
  pre_process_default.
  split.
  - simpl.
    split.
    + exact PreH1.
    + rewrite Zlength_nil.
      lia.
  - apply (proof_of_write_decimal_entail_wit_1_split_goal_spatial
      digits_pre value_pre buf_pre PreH1 PreH2 PreH3 PreH4) in H.
    exact H.
Qed.

Lemma proof_of_write_decimal_entail_wit_2 : write_decimal_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_write_decimal_return_wit_1 : write_decimal_return_wit_1.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_1_1 : split_words_entail_wit_1_1.
Proof.
  right.
  pre_process_default.
  assert_current_entailment_as H Hent.
  - Exists (@nil Z). Exists (@nil (list Z)).
    sep_apply PtrArray.undef_full_to_undef_seg.
    rewrite (PtrArray.seg_empty retval_3 0 0).
    cbn [split_words_rows_heap_125].
    unfold store_string.
    entailer!.
    all: (rewrite PreH7; apply string_length_nonneg).
  - apply Hent; exact H.
Qed.

Lemma proof_of_split_words_entail_wit_1_2 : split_words_entail_wit_1_2.
Proof.
  right.
  pre_process_default.
  assert_current_entailment_as H Hent.
  - Exists (@nil Z). Exists (@nil (list Z)).
    sep_apply PtrArray.undef_full_to_undef_seg.
    rewrite (PtrArray.seg_empty retval_3 0 0).
    cbn [split_words_rows_heap_125].
    unfold store_string.
    entailer!.
    all: (rewrite PreH8; apply string_length_nonneg).
  - apply Hent; exact H.
Qed.

Lemma proof_of_split_words_entail_wit_2 : split_words_entail_wit_2.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  entailer!.
  - rewrite Z.add_0_r.
    apply Zsublist_nil.
    lia.
Qed.

Lemma proof_of_split_words_entail_wit_3 : split_words_entail_wit_3.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  entailer!.
  rewrite (c_string_Znth_inside str_l (start + k) 0) by lia.
  rewrite <- (Zsublist_Zsublist (i := k + 1) (j := i) (k := 0) (m := start) (l := str_l)) by lia.
  rewrite <- (Zsublist_Zsublist (i := k) (j := i) (k := 0) (m := start) (l := str_l)) by lia.
  rewrite helper_sublist_snoc_Z by lia.
  rewrite Znth_sublist by lia.
  reflexivity.
Qed.

Lemma proof_of_split_words_entail_wit_4 : split_words_entail_wit_4.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  replace k with len by lia.
  replace (start + len) with i by lia.
  unfold word_payload_125.
  entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_5 : split_words_entail_wit_5.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  unfold word_row_125, word_payload_125, c_string.
  entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_6_1 : split_words_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_7 : split_words_entail_wit_7.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  entailer!.
  - rewrite Z.add_0_r.
    apply Zsublist_nil.
    lia.
Qed.

Lemma proof_of_split_words_entail_wit_8 : split_words_entail_wit_8.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  entailer!.
  rewrite (c_string_Znth_inside str_l (start + k) 0) by lia.
  rewrite <- (Zsublist_Zsublist (i := k + 1) (j := n) (k := 0) (m := start) (l := str_l)) by lia.
  rewrite <- (Zsublist_Zsublist (i := k) (j := n) (k := 0) (m := start) (l := str_l)) by lia.
  rewrite helper_sublist_snoc_Z by lia.
  rewrite Znth_sublist by lia.
  reflexivity.
Qed.

Lemma proof_of_split_words_entail_wit_9 : split_words_entail_wit_9.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  replace k with len by lia.
  replace (start + len) with n by lia.
  unfold word_payload_125.
  entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_10 : split_words_entail_wit_10.
Proof.
  right.
  pre_process_default.
  Exists output_rows_2.
  unfold word_row_125, word_payload_125, c_string.
  entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_11_2 : split_words_entail_wit_11_2.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_12_split_goal_1 : split_words_entail_wit_12_split_goal_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_split_words_entail_wit_12_split_goal_2 : split_words_entail_wit_12_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  rewrite PreH7.
  apply string_length_nonneg.
Qed.

Lemma proof_of_split_words_entail_wit_12_split_goal_3 : split_words_entail_wit_12_split_goal_3.
Proof.
  pre_process_default.
  entailer!.
  rewrite PreH7.
  apply string_length_nonneg.
Qed.

Lemma proof_of_split_words_entail_wit_12_split_goal_spatial : split_words_entail_wit_12_split_goal_spatial.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_split_words_entail_wit_12 : split_words_entail_wit_12.
Proof.
  right.
  pre_process_default.
  entailer!.
  all: rewrite PreH7; apply string_length_nonneg.
Qed.

Lemma proof_of_split_words_entail_wit_13_1_split_goal_1 : split_words_entail_wit_13_1_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_1_split_goal_spatial : split_words_entail_wit_13_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_1 : split_words_entail_wit_13_1.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_13_2_split_goal_1 : split_words_entail_wit_13_2_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_2_split_goal_spatial : split_words_entail_wit_13_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_2 : split_words_entail_wit_13_2.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_13_3_split_goal_1 : split_words_entail_wit_13_3_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_3_split_goal_spatial : split_words_entail_wit_13_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_3 : split_words_entail_wit_13_3.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_13_4_split_goal_1 : split_words_entail_wit_13_4_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_4_split_goal_spatial : split_words_entail_wit_13_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_4 : split_words_entail_wit_13_4.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_14 : split_words_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_split_words_return_wit_1 : split_words_return_wit_1.
Proof. Admitted. 

Lemma proof_of_split_words_return_wit_2 : split_words_return_wit_2.
Proof. Admitted. 
