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
From SimpleC.EE.CAV.verify_20260609_175746v_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof.
  unfold append_roman_digit_return_wit_1.
  pre_process.
  Exists (one_pre :: ten_pre :: nil).
  entailer!.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    rewrite <- app_assoc. simpl. cancel.
  - assert (digit_pre = 9) by lia. subst digit_pre.
    unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  unfold append_roman_digit_return_wit_2.
  pre_process.
  Exists (five_pre :: one_pre :: one_pre :: one_pre :: nil).
  entailer!.
  - replace ((((pos_pre + 1) + 1) + 1) + 1) with (pos_pre + 4) by lia.
    replace ((pos_pre + 3) + 1) with (pos_pre + 4) by lia.
    repeat rewrite <- app_assoc. simpl. cancel.
  - assert (digit_pre = 8) by lia. subst digit_pre.
    unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  unfold append_roman_digit_return_wit_3.
  pre_process.
  Exists (five_pre :: one_pre :: one_pre :: nil).
  entailer!.
  - replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
    replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
    repeat rewrite <- app_assoc. simpl. cancel.
  - assert (digit_pre = 7) by lia. subst digit_pre.
    unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  unfold append_roman_digit_return_wit_4.
  pre_process.
  Exists (five_pre :: one_pre :: nil).
  entailer!.
  - replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
    rewrite <- app_assoc. simpl. cancel.
  - assert (digit_pre = 6) by lia. subst digit_pre.
    unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  unfold append_roman_digit_return_wit_5.
  pre_process.
  Exists (five_pre :: nil).
  entailer!.
  assert (digit_pre = 5) by lia. subst digit_pre.
  unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  unfold append_roman_digit_return_wit_6.
  pre_process.
  Exists (one_pre :: five_pre :: nil).
  entailer!.
  - replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
    rewrite <- app_assoc. simpl. cancel.
  - assert (digit_pre = 4) by lia. subst digit_pre.
    unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  unfold append_roman_digit_return_wit_7.
  pre_process.
  Exists (one_pre :: one_pre :: one_pre :: nil).
  entailer!.
  - replace (((pos_pre + 1) + 1) + 1) with (pos_pre + 3) by lia.
    replace ((pos_pre + 2) + 1) with (pos_pre + 3) by lia.
    repeat rewrite <- app_assoc. simpl. cancel.
  - assert (digit_pre = 3) by lia. subst digit_pre.
    unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  unfold append_roman_digit_return_wit_8.
  pre_process.
  Exists (one_pre :: one_pre :: nil).
  entailer!.
  - replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
    rewrite <- app_assoc. simpl. cancel.
  - assert (digit_pre = 2) by lia. subst digit_pre.
    unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  unfold append_roman_digit_return_wit_9.
  pre_process.
  Exists (one_pre :: nil).
  entailer!.
  assert (digit_pre = 1) by lia. subst digit_pre.
  unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  unfold append_roman_digit_return_wit_10.
  pre_process.
  Exists (@nil Z).
  entailer!.
  - rewrite app_nil_r. cancel.
  - rewrite Zlength_nil. lia.
  - subst digit_pre. unfold roman_digit, roman_digit_list. reflexivity.
Qed.

Lemma proof_of_append_roman_thousand_return_wit_1 : append_roman_thousand_return_wit_1.
Proof.
  unfold append_roman_thousand_return_wit_1.
  pre_process.
  Exists (@nil Z).
  entailer!.
  - unfold CharArray.undef_full, CharArray.full, CharArray.undef_seg, store_undef_array.
    replace (cap - 0) with cap by lia.
    unfold store_array. simpl. cancel.
    entailer!.
  - unfold roman_thousand, roman_thousand_list.
    apply Z.eqb_neq in H. now rewrite H.
Qed.

Lemma proof_of_append_roman_thousand_return_wit_2 : append_roman_thousand_return_wit_2.
Proof.
  unfold append_roman_thousand_return_wit_2.
  pre_process.
  Exists (109 :: nil).
  entailer!.
  - unfold CharArray.full, CharArray.undef_seg, store_array. simpl.
    cancel. entailer!.
  - unfold roman_thousand, roman_thousand_list.
    subst number_pre. reflexivity.
Qed.

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Proof.
  unfold p156_int_to_mini_romank_partial_solve_wit_3_pure.
  pre_process.
  match goal with
  | Hrt : roman_thousand _ _ |- _ =>
      unfold roman_thousand, roman_thousand_list in Hrt
  end.
  destruct (Z.eqb_spec number_pre 1000) as [->|Hneq]; simpl in *; subst.
  - entailer!; lia.
  - assert (0 <= (number_pre / 100) mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    rewrite Zlength_nil in *.
    unfold CharArray.full, store_array in *. simpl in *.
    entailer!; lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Proof. Admitted.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Proof.
  unfold p156_int_to_mini_romank_partial_solve_wit_5_pure.
  pre_process.
  repeat match goal with
  | Hrt : roman_thousand _ _ |- _ =>
      unfold roman_thousand, roman_thousand_list in Hrt
  | Hrd : roman_digit _ _ _ _ _ |- _ =>
      unfold roman_digit, roman_digit_list in Hrd
  end.
  destruct (Z.eqb_spec number_pre 1000); subst; simpl in *; subst;
  assert (0 <= number_pre mod 10 < 10) by (apply Z.mod_pos_bound; lia);
  assert (0 <= (number_pre / 10) mod 10 < 10) by (apply Z.mod_pos_bound; lia);
  assert (0 <= (number_pre / 100) mod 10 < 10) by (apply Z.mod_pos_bound; lia);
  destruct (((number_pre / 100) mod 10)) eqn:Hd1; simpl in *; subst;
  destruct (((number_pre / 10) mod 10)) eqn:Hd2; simpl in *; subst; entailer!; lia.
Qed.
