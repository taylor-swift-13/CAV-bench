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
From SimpleC.EE.CAV.verify_20260712_12384214034_p117_select_words Require Import p117_select_words_goal.
From SimpleC.EE.CAV.verify_20260712_12384214034_p117_select_words Require Import p117_select_words_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.CAV.verify_20260712_12384214034_p117_select_words.deps.p117_select_words.
Local Open Scope sac.

Lemma proof_of_is_consonant_char_return_wit_1 : is_consonant_char_return_wit_1.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold is_consonant_z_117, is_letter_z_117.
  assert (Z.leb 65 ch_pre = false) by (apply Z.leb_gt; lia).
  assert (Z.leb 97 ch_pre = false) by (apply Z.leb_gt; lia).
  rewrite H, H0.
  reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_2 : is_consonant_char_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold is_consonant_z_117, is_letter_z_117.
  assert (Z.leb 65 ch_pre = true) by (apply Z.leb_le; lia).
  assert (Z.leb ch_pre 90 = false) by (apply Z.leb_gt; lia).
  assert (Z.leb 97 ch_pre = false) by (apply Z.leb_gt; lia).
  rewrite H, H0, H1.
  reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_3 : is_consonant_char_return_wit_3.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold is_consonant_z_117, is_letter_z_117.
  assert (Z.leb 65 ch_pre = true) by (apply Z.leb_le; lia).
  assert (Z.leb ch_pre 90 = false) by (apply Z.leb_gt; lia).
  assert (Z.leb 97 ch_pre = true) by (apply Z.leb_le; lia).
  assert (Z.leb ch_pre 122 = false) by (apply Z.leb_gt; lia).
  rewrite H, H0, H1, H2.
  reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_4 : is_consonant_char_return_wit_4.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_5 : is_consonant_char_return_wit_5.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_6 : is_consonant_char_return_wit_6.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_7 : is_consonant_char_return_wit_7.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_8 : is_consonant_char_return_wit_8.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_9 : is_consonant_char_return_wit_9.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_10 : is_consonant_char_return_wit_10.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_11 : is_consonant_char_return_wit_11.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_12 : is_consonant_char_return_wit_12.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_13 : is_consonant_char_return_wit_13.
Proof.
  pre_process.
  subst ch_pre.
  Left.
  entailer!.
Qed.

Lemma proof_of_is_consonant_char_return_wit_14 : is_consonant_char_return_wit_14.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117.
  assert (Z.leb 65 ch_pre = true) by (apply Z.leb_le; lia).
  assert (Z.leb ch_pre 90 = true) by (apply Z.leb_le; lia).
  assert (Z.leb 97 ch_pre = false) by (apply Z.leb_gt; lia).
  assert ((ch_pre =? 65)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 69)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 73)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 79)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 85)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 97)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 101)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 105)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 111)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 117)%Z = false) by (apply Z.eqb_neq; lia).
  rewrite H, H0, H1.
  rewrite H2, H3, H4, H5, H6, H7, H8, H9, H10, H11.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_15 : is_consonant_char_return_wit_15.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117.
  assert (Z.leb 65 ch_pre = true) by (apply Z.leb_le; lia).
  assert (Z.leb ch_pre 90 = false) by (apply Z.leb_gt; lia).
  assert (Z.leb 97 ch_pre = true) by (apply Z.leb_le; lia).
  assert (Z.leb ch_pre 122 = true) by (apply Z.leb_le; lia).
  assert ((ch_pre =? 65)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 69)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 73)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 79)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 85)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 97)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 101)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 105)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 111)%Z = false) by (apply Z.eqb_neq; lia).
  assert ((ch_pre =? 117)%Z = false) by (apply Z.eqb_neq; lia).
  rewrite H, H0, H1, H2.
  rewrite H3, H4, H5, H6, H7, H8, H9, H10, H11, H12.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_select_words_entail_wit_1 : select_words_entail_wit_1.
Proof.
  pre_process.
  Right.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  split_pure_spatial.
  - unfold string_lib.store_string.
    sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 (retval + 1)).
    rewrite PtrArray.seg_empty.
    simpl.
    entailer!.
  - entailer!.
    + unfold select_scan_state_117, select_completed_rows_117, select_current_117.
      simpl.
      repeat split.
      * lia.
      * apply string_length_nonneg.
      * left.
        repeat split; reflexivity.
    + rewrite PreH3.
      apply string_length_nonneg.
    + rewrite PreH3.
      apply string_length_nonneg.
Qed.

Lemma proof_of_select_words_entail_wit_2_1 : select_words_entail_wit_2_1.
Proof.
  unfold select_words_entail_wit_2_1; left; intros.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - unfold string_lib.store_string, word_payload_117.
    replace (Z.add start 0) with start by lia.
    rewrite Zsublist_nil by lia.
    rewrite CharArray.full_empty.
    sep_apply_l_atomic
      (CharArray.undef_full_to_undef_seg retval (Z.add (Z.sub i start) 1)).
    entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_select_words_entail_wit_2_2 : select_words_entail_wit_2_2.
Proof.
  unfold select_words_entail_wit_2_2; right; intros.
  Exists output_rows_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold word_payload_117.
    rewrite Zsublist_nil by lia.
    reflexivity.
Qed.

Lemma proof_of_select_words_entail_wit_3 : select_words_entail_wit_3.
Proof.
  unfold select_words_entail_wit_3; right; intros.
  Exists output_rows_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
    assert (Hk : k < i - start) by (rewrite <- PreH12; exact PreH2).
    assert (Hidx : 0 <= start + k < string_length str_l).
    { split.
      - lia.
      - rewrite <- PreH8.
        lia.
    }
    unfold word_payload_117.
    rewrite c_string_Znth_inside by exact Hidx.
    change (sublist start (start + k) str_l +:: Znth (start + k) str_l 0 =
            sublist start (start + (k + 1)) str_l)
      with ((sublist start (start + k) str_l ++ (Znth (start + k) str_l 0 :: nil)) =
            sublist start (start + (k + 1)) str_l).
    rewrite <- sublist_single by exact Hidx.
    replace (start + k + 1) with (start + (k + 1)) by lia.
    rewrite <- (sublist_split start (start + (k + 1)) (start + k) str_l).
    + reflexivity.
    + lia.
    + unfold string_length in PreH8.
      rewrite <- PreH8.
      lia.
Qed.

Lemma proof_of_select_words_entail_wit_4 : select_words_entail_wit_4.
Proof.
  unfold select_words_entail_wit_4; right; intros.
  Exists output_rows_2.
  split_pure_spatial.
  - assert (k = len) by lia.
    subst k.
    replace (start + len) with i by lia.
    unfold word_row_117, word_payload_117, string_lib.c_string.
    entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_select_words_entail_wit_5_1 : select_words_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_2 : select_words_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_3 : select_words_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_4 : select_words_entail_wit_5_4.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_5 : select_words_entail_wit_5_5.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_6 : select_words_entail_wit_5_6.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_7 : select_words_entail_wit_5_7.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_8 : select_words_entail_wit_5_8.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_9 : select_words_entail_wit_5_9.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_10 : select_words_entail_wit_5_10.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_11 : select_words_entail_wit_5_11.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_12 : select_words_entail_wit_5_12.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5_13 : select_words_entail_wit_5_13.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_6_1 : select_words_entail_wit_6_1.
Proof.
  unfold select_words_entail_wit_6_1; right; intros.
  assert (i = n) by lia.
  subst i.
  Exists output_rows_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold word_payload_117.
    rewrite Zsublist_nil by lia.
    reflexivity.
Qed.

Lemma proof_of_select_words_entail_wit_6_2 : select_words_entail_wit_6_2.
Proof.
  unfold select_words_entail_wit_6_2; right; intros.
  assert (i = n) by lia.
  subst i.
  Exists output_rows_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold word_payload_117.
    rewrite Zsublist_nil by lia.
    reflexivity.
Qed.

Lemma proof_of_select_words_entail_wit_7 : select_words_entail_wit_7.
Proof.
  unfold select_words_entail_wit_7; right; intros.
  Exists output_rows_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
    assert (Hidx : 0 <= start + k < string_length str_l).
    { split.
      - lia.
      - rewrite <- PreH6.
        lia.
    }
    unfold word_payload_117.
    rewrite c_string_Znth_inside by exact Hidx.
    change
      (sublist start (start + k) str_l +:: Znth (start + k) str_l 0 =
       sublist start (start + (k + 1)) str_l)
      with
      ((sublist start (start + k) str_l ++ (Znth (start + k) str_l 0 :: nil)) =
       sublist start (start + (k + 1)) str_l).
    rewrite <- sublist_single by exact Hidx.
    replace (start + k + 1) with (start + (k + 1)) by lia.
    rewrite <- (sublist_split start (start + (k + 1)) (start + k) str_l).
    + reflexivity.
    + lia.
    + unfold string_length in PreH6.
      rewrite <- PreH6.
      lia.
Qed.

Lemma proof_of_select_words_entail_wit_8 : select_words_entail_wit_8.
Proof.
  unfold select_words_entail_wit_8; right; intros.
  Exists output_rows_2.
  split_pure_spatial.
  - assert (k = len) by lia.
    subst k.
    replace (start + len) with n by lia.
    unfold word_row_117, word_payload_117, string_lib.c_string.
    entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_select_words_return_wit_1 : select_words_return_wit_1.
Proof. Admitted. 

Lemma proof_of_select_words_return_wit_2 : select_words_return_wit_2.
Proof. Admitted. 

Lemma proof_of_select_words_return_wit_3 : select_words_return_wit_3.
Proof. Admitted. 

Lemma proof_of_select_words_return_wit_4 : select_words_return_wit_4.
Proof. Admitted. 

Lemma proof_of_select_words_return_wit_5 : select_words_return_wit_5.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_9_pure : select_words_partial_solve_wit_9_pure.
Proof.
  pre_process.
  assert (Hchar : 0 <= Znth i (c_string str_l) 0 <= 127).
  { unfold valid_select_words_input_117, valid_select_words_char_117 in PreH26.
    assert (Hi : 0 <= i < Zlength str_l).
    { unfold string_length in PreH7.
      lia.
    }
    pose proof (PreH26 i Hi) as Hvalid.
    pose proof (c_string_Znth_inside str_l i 0) as Hcstr.
    rewrite <- Hcstr in Hvalid.
    2:{ unfold string_length; exact Hi. }
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_select_words_partial_solve_wit_10_pure : select_words_partial_solve_wit_10_pure.
Proof.
  pre_process.
  assert (Hchar : 0 <= Znth i (c_string str_l) 0 <= 127).
  { unfold valid_select_words_input_117, valid_select_words_char_117 in PreH26.
    assert (Hi : 0 <= i < Zlength str_l).
    { unfold string_length in PreH7.
      lia.
    }
    pose proof (PreH26 i Hi) as Hvalid.
    pose proof (c_string_Znth_inside str_l i 0) as Hcstr.
    rewrite <- Hcstr in Hvalid.
    2:{ unfold string_length; exact Hi. }
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_select_words_partial_solve_wit_11_pure : select_words_partial_solve_wit_11_pure.
Proof.
  pre_process.
  assert (Hchar : 0 <= Znth i (c_string str_l) 0 <= 127).
  { unfold valid_select_words_input_117, valid_select_words_char_117 in PreH26.
    assert (Hi : 0 <= i < Zlength str_l).
    { unfold string_length in PreH7.
      lia.
    }
    pose proof (PreH26 i Hi) as Hvalid.
    pose proof (c_string_Znth_inside str_l i 0) as Hcstr.
    rewrite <- Hcstr in Hvalid.
    2:{ unfold string_length; exact Hi. }
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_select_words_partial_solve_wit_12_pure : select_words_partial_solve_wit_12_pure.
Proof.
  pre_process.
  assert (Hchar : 0 <= Znth i (c_string str_l) 0 <= 127).
  { unfold valid_select_words_input_117, valid_select_words_char_117 in PreH26.
    assert (Hi : 0 <= i < Zlength str_l).
    { unfold string_length in PreH7.
      lia.
    }
    pose proof (PreH26 i Hi) as Hvalid.
    pose proof (c_string_Znth_inside str_l i 0) as Hcstr.
    rewrite <- Hcstr in Hvalid.
    2:{ unfold string_length; exact Hi. }
    lia.
  }
  entailer!.
Qed.
