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
From SimpleC.EE.CAV.verify_20260720_00565611538_p117_select_words Require Import p117_select_words_goal.
From SimpleC.EE.CAV.verify_20260720_00565611538_p117_select_words Require Import p117_select_words_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p117_select_words.
Local Open Scope sac.

Lemma proof_of_is_consonant_char_return_wit_1 : is_consonant_char_return_wit_1.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_2 : is_consonant_char_return_wit_2.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_3 : is_consonant_char_return_wit_3.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_4 : is_consonant_char_return_wit_4.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_5 : is_consonant_char_return_wit_5.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_6 : is_consonant_char_return_wit_6.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_7 : is_consonant_char_return_wit_7.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_8 : is_consonant_char_return_wit_8.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_9 : is_consonant_char_return_wit_9.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_10 : is_consonant_char_return_wit_10.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_11 : is_consonant_char_return_wit_11.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_12 : is_consonant_char_return_wit_12.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_13 : is_consonant_char_return_wit_13.
Proof.
  intros ch_pre *.
  pre_process.
  Left.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_14 : is_consonant_char_return_wit_14.
Proof.
  intros ch_pre *.
  pre_process.
  Right.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_is_consonant_char_return_wit_15 : is_consonant_char_return_wit_15.
Proof.
  intros ch_pre *.
  pre_process.
  Right.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold is_consonant_z_117, is_letter_z_117, is_vowel_z_117; simpl;
      repeat (match goal with
      | |- context [Z.leb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.leb a b = true) by (apply Z.leb_le; lia); rewrite H
                | let H := fresh in assert (H : Z.leb a b = false) by (apply Z.leb_gt; lia); rewrite H ]
      | |- context [Z.eqb ?a ?b] =>
          first [ let H := fresh in assert (H : Z.eqb a b = true) by (apply Z.eqb_eq; lia); rewrite H
                | let H := fresh in assert (H : Z.eqb a b = false) by (apply Z.eqb_neq; lia); rewrite H ]
      end); simpl; reflexivity.
Qed.

Lemma proof_of_select_words_safety_wit_43_split_goal_1 : select_words_safety_wit_43_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_safety_wit_43_split_goal_2 : select_words_safety_wit_43_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_safety_wit_43 : select_words_safety_wit_43.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_1 : select_words_entail_wit_1.
Proof.
  left.
  intros need_pre s_pre str_l retval retval_2 retval_3 *.
  pre_process.
  Exists nil. Exists nil.
  split_pure_spatial.
  - unfold store_string; sep_apply (PtrArray.undef_full_to_undef_seg); repeat cancel; unfold PtrArray.seg; simpl; entailer!.
  - split_pures; repeat dump_pre_spatial;
    try assumption; try lia; try reflexivity;
    try (unfold string_length; apply Zlength_nonneg);
    try (unfold select_scan_state_117, select_completed_rows_117, select_completed_payloads_117, select_current_117, select_state_nat_117; cbn;
         repeat split; try lia; try reflexivity; try (unfold string_length; apply Zlength_nonneg);
         try (left; repeat split; try reflexivity; try lia; try (unfold string_length; apply Zlength_nonneg))).
Qed.

Lemma proof_of_select_words_entail_wit_2 : select_words_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_3 : select_words_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_4 : select_words_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_5 : select_words_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_6_split_goal_1 : select_words_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_6_split_goal_2 : select_words_entail_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_6_split_goal_3 : select_words_entail_wit_6_split_goal_3.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_6_split_goal_spatial : select_words_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_6 : select_words_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_7_split_goal_1 : select_words_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_7_split_goal_2 : select_words_entail_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_7_split_goal_spatial : select_words_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_7 : select_words_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_8_split_goal_1 : select_words_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_8_split_goal_2 : select_words_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_8_split_goal_spatial : select_words_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_8 : select_words_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_1_split_goal_1 : select_words_entail_wit_9_1_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_1_split_goal_2 : select_words_entail_wit_9_1_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_1_split_goal_3 : select_words_entail_wit_9_1_split_goal_3.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_1_split_goal_4 : select_words_entail_wit_9_1_split_goal_4.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_1_split_goal_spatial : select_words_entail_wit_9_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_1 : select_words_entail_wit_9_1.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_2_split_goal_1 : select_words_entail_wit_9_2_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_2_split_goal_2 : select_words_entail_wit_9_2_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_2_split_goal_3 : select_words_entail_wit_9_2_split_goal_3.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_2_split_goal_4 : select_words_entail_wit_9_2_split_goal_4.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_2_split_goal_spatial : select_words_entail_wit_9_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_2 : select_words_entail_wit_9_2.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_3_split_goal_1 : select_words_entail_wit_9_3_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_3_split_goal_2 : select_words_entail_wit_9_3_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_3_split_goal_3 : select_words_entail_wit_9_3_split_goal_3.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_3_split_goal_4 : select_words_entail_wit_9_3_split_goal_4.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_3_split_goal_spatial : select_words_entail_wit_9_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_3 : select_words_entail_wit_9_3.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_9_4_split_goal_1 : select_words_entail_wit_9_4_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_4_split_goal_2 : select_words_entail_wit_9_4_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_4_split_goal_3 : select_words_entail_wit_9_4_split_goal_3.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_4_split_goal_4 : select_words_entail_wit_9_4_split_goal_4.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_4_split_goal_spatial : select_words_entail_wit_9_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_9_4 : select_words_entail_wit_9_4.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_11 : select_words_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_12 : select_words_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_13 : select_words_entail_wit_13.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_14 : select_words_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_15 : select_words_entail_wit_15.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_16_1_split_goal_1 : select_words_entail_wit_16_1_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_1_split_goal_2 : select_words_entail_wit_16_1_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_1_split_goal_3 : select_words_entail_wit_16_1_split_goal_3.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_1_split_goal_4 : select_words_entail_wit_16_1_split_goal_4.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_1_split_goal_5 : select_words_entail_wit_16_1_split_goal_5.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_1_split_goal_spatial : select_words_entail_wit_16_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_1 : select_words_entail_wit_16_1.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_16_2_split_goal_1 : select_words_entail_wit_16_2_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_2_split_goal_2 : select_words_entail_wit_16_2_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_2_split_goal_3 : select_words_entail_wit_16_2_split_goal_3.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_2_split_goal_spatial : select_words_entail_wit_16_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_2 : select_words_entail_wit_16_2.
Proof. Admitted. 

Lemma proof_of_select_words_entail_wit_16_3_split_goal_1 : select_words_entail_wit_16_3_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_3_split_goal_2 : select_words_entail_wit_16_3_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_3_split_goal_3 : select_words_entail_wit_16_3_split_goal_3.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_3_split_goal_4 : select_words_entail_wit_16_3_split_goal_4.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_3_split_goal_spatial : select_words_entail_wit_16_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_select_words_entail_wit_16_3 : select_words_entail_wit_16_3.
Proof. Admitted. 

Lemma proof_of_select_words_return_wit_1 : select_words_return_wit_1.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_4_pure_split_goal_1 : select_words_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_4_pure : select_words_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_8_pure_split_goal_1 : select_words_partial_solve_wit_8_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_8_pure_split_goal_2 : select_words_partial_solve_wit_8_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_8_pure : select_words_partial_solve_wit_8_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_9_pure_split_goal_1 : select_words_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_9_pure_split_goal_2 : select_words_partial_solve_wit_9_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_9_pure : select_words_partial_solve_wit_9_pure.
Proof. Admitted. 

Lemma proof_of_select_words_partial_solve_wit_10_pure_split_goal_1 : select_words_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_select_words_partial_solve_wit_10_pure : select_words_partial_solve_wit_10_pure.
Proof. Admitted. 

