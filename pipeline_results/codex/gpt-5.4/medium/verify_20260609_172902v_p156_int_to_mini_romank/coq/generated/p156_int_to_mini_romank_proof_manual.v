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
From SimpleC.EE.CAV.verify_20260609_172902v_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
From SimpleC.EE.CAV.verify_20260609_172902v_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_manual_oracle.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof.
  unfold append_roman_digit_return_wit_1.
  intros.
  Exists [one_pre; ten_pre].
  replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
  replace (app (app prefix [one_pre]) [ten_pre]) with
      (app prefix [one_pre; ten_pre]) by (simpl; rewrite <- app_assoc; reflexivity).
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 9) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  unfold append_roman_digit_return_wit_2.
  intros.
  Exists [five_pre; one_pre; one_pre; one_pre].
  replace ((((pos_pre + 1) + 1) + 1) + 1) with (pos_pre + 4) by lia.
  replace ((pos_pre + 3) + 1) with (pos_pre + 4) by lia.
  replace (app (app (app (app prefix [five_pre]) [one_pre]) [one_pre]) [one_pre]) with
      (app prefix [five_pre; one_pre; one_pre; one_pre])
    by (simpl; repeat rewrite <- app_assoc; reflexivity).
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 8) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  unfold append_roman_digit_return_wit_3.
  intros.
  Exists [five_pre; one_pre; one_pre].
  replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
  replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
  replace (app (app (app prefix [five_pre]) [one_pre]) [one_pre]) with
      (app prefix [five_pre; one_pre; one_pre])
    by (simpl; repeat rewrite <- app_assoc; reflexivity).
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 7) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  unfold append_roman_digit_return_wit_4.
  intros.
  Exists [five_pre; one_pre].
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  replace (app (app prefix [five_pre]) [one_pre]) with
      (app prefix [five_pre; one_pre]) by (simpl; rewrite <- app_assoc; reflexivity).
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 6) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  unfold append_roman_digit_return_wit_5.
  intros.
  Exists [five_pre].
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 5) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  unfold append_roman_digit_return_wit_6.
  intros.
  Exists [one_pre; five_pre].
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  replace (app (app prefix [one_pre]) [five_pre]) with
      (app prefix [one_pre; five_pre]) by (simpl; rewrite <- app_assoc; reflexivity).
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 4) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  unfold append_roman_digit_return_wit_7.
  intros.
  Exists [one_pre; one_pre; one_pre].
  replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
  replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
  replace (app (app (app prefix [one_pre]) [one_pre]) [one_pre]) with
      (app prefix [one_pre; one_pre; one_pre])
    by (simpl; repeat rewrite <- app_assoc; reflexivity).
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 3) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  unfold append_roman_digit_return_wit_8.
  intros.
  Exists [one_pre; one_pre].
  replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
  replace (app (app prefix [one_pre]) [one_pre]) with
      (app prefix [one_pre; one_pre]) by (simpl; rewrite <- app_assoc; reflexivity).
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 2) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  unfold append_roman_digit_return_wit_9.
  intros.
  Exists [one_pre].
  entailer!.
  unfold roman_digit, roman_digit_list.
  assert (digit_pre = 1) by lia.
  subst digit_pre.
  reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  unfold append_roman_digit_return_wit_10.
  intros.
  Exists nil.
  rewrite app_nil_r.
  entailer!.
  - rewrite Zlength_nil. lia.
  - unfold roman_digit, roman_digit_list.
    assert (digit_pre = 0) by lia.
    subst digit_pre.
    simpl.
    auto.
Qed.

Lemma proof_of_append_roman_thousand_return_wit_1 : append_roman_thousand_return_wit_1.
Proof.
  exact oracle_proof_of_append_roman_thousand_return_wit_1.
Qed.

Lemma proof_of_append_roman_thousand_return_wit_2 : append_roman_thousand_return_wit_2.
Proof.
  exact oracle_proof_of_append_roman_thousand_return_wit_2.
Qed.

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof. exact oracle_proof_of_p156_int_to_mini_romank_return_wit_1. Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Proof. exact oracle_proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure. Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Proof. exact oracle_proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure. Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Proof. exact oracle_proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure. Qed.
