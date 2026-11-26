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
From SimpleC.EE.CAV.verify_20260720_05490823093_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list_scope.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof.
  pre_process.
  assert (digit_pre = 9) by lia.
  subst digit_pre.
  Exists (one_pre :: ten_pre :: nil).
  split_pure_spatial.
  - replace (prefix ++ one_pre :: ten_pre :: nil)
      with ((prefix ++ one_pre :: nil) ++ ten_pre :: nil)
      by (rewrite <- (app_assoc prefix (one_pre :: nil) (ten_pre :: nil)); reflexivity).
    cancel.
  - split_pures; all: dump_pre_spatial; try lia; try reflexivity.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  pre_process.
  subst digit_pre.
  Exists (five_pre :: one_pre :: one_pre :: one_pre :: nil).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  pre_process.
  subst digit_pre.
  Exists (five_pre :: one_pre :: one_pre :: nil).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  pre_process.
  subst digit_pre.
  Exists (five_pre :: one_pre :: nil).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  pre_process.
  subst digit_pre.
  Exists (five_pre :: nil).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  pre_process.
  subst digit_pre.
  Exists (one_pre :: five_pre :: nil).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  pre_process.
  subst digit_pre.
  Exists (one_pre :: one_pre :: one_pre :: nil).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  pre_process.
  subst digit_pre.
  Exists (one_pre :: one_pre :: nil).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  pre_process.
  subst digit_pre.
  Exists (one_pre :: nil).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  pre_process.
  subst digit_pre.
  Exists (@nil Z).
  repeat rewrite <- app_assoc.
  repeat (split_pure_spatial || split_pures).
  all: first [cancel | dump_pre_spatial; simpl; reflexivity | dump_pre_spatial; simpl; lia].
Qed.
