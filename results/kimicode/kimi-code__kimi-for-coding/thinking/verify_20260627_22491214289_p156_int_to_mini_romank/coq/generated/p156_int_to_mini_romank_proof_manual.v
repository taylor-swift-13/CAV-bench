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
From SimpleC.EE.CAV.verify_20260627_22491214289_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal p156_int_to_mini_romank_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof.
  pre_process.
  Exists (cons one_pre (cons ten_pre nil)).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 2) prefix (cons one_pre nil) (cons ten_pre nil)).
    simpl.
    cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 9) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  pre_process.
  Exists (cons five_pre (cons one_pre (cons one_pre (cons one_pre nil)))).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    replace (pos_pre + 2 + 1) with (pos_pre + 3) by lia.
    replace (pos_pre + 3 + 1) with (pos_pre + 4) by lia.
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 4) ((prefix ++ five_pre :: nil) ++ one_pre :: nil) (cons one_pre nil) (cons one_pre nil)).
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 4) (prefix ++ five_pre :: nil) (cons one_pre nil) (cons one_pre (cons one_pre nil))).
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 4) prefix (cons five_pre nil) (cons one_pre (cons one_pre (cons one_pre nil)))).
    simpl.
    cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 8) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  pre_process.
  Exists (cons five_pre (cons one_pre (cons one_pre nil))).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    replace (pos_pre + 2 + 1) with (pos_pre + 3) by lia.
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 3) (prefix ++ five_pre :: nil) (cons one_pre nil) (cons one_pre nil)).
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 3) prefix (cons five_pre nil) (cons one_pre (cons one_pre nil))).
    simpl.
    cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 7) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  pre_process.
  Exists (cons five_pre (cons one_pre nil)).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 2) prefix (cons five_pre nil) (cons one_pre nil)).
    simpl.
    cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 6) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  pre_process.
  Exists (cons five_pre nil).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 5) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  pre_process.
  Exists (cons one_pre (cons five_pre nil)).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 2) prefix (cons one_pre nil) (cons five_pre nil)).
    simpl.
    cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 4) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  pre_process.
  Exists (cons one_pre (cons one_pre (cons one_pre nil))).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    replace (pos_pre + 2 + 1) with (pos_pre + 3) by lia.
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 3) (prefix ++ one_pre :: nil) (cons one_pre nil) (cons one_pre nil)).
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 3) prefix (cons one_pre nil) (cons one_pre (cons one_pre nil))).
    simpl.
    cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 3) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  pre_process.
  Exists (cons one_pre (cons one_pre nil)).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 2) prefix (cons one_pre nil) (cons one_pre nil)).
    simpl.
    cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 2) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  pre_process.
  Exists (cons one_pre nil).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 1) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - rewrite app_nil_r. cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 0) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.
