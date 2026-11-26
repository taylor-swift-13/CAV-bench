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
From SimpleC.EE.CAV.proof_20260626_01145531865_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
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
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - replace (pos_pre + 2) with (pos_pre + 1 + 1) by lia.
    replace (prefix ++ one_pre :: ten_pre :: nil)
      with ((prefix ++ one_pre :: nil) ++ ten_pre :: nil)
      by (rewrite <- app_assoc; reflexivity).
    cancel.
  - split_pures.
    + assert (digit_pre = 9) by lia.
      subst digit_pre.
      dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rewrite Zlength_cons.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  pre_process.
  Exists (cons five_pre (cons one_pre (cons one_pre (cons one_pre nil)))).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - replace (pos_pre + 4) with (((pos_pre + 1) + 1) + 1 + 1) by lia.
    replace (prefix ++ five_pre :: one_pre :: one_pre :: one_pre :: nil)
      with ((((prefix ++ five_pre :: nil) ++ one_pre :: nil) ++ one_pre :: nil) ++ one_pre :: nil)
      by (repeat rewrite <- app_assoc; reflexivity).
    cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_cons, Zlength_cons, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  pre_process.
  Exists (cons five_pre (cons one_pre (cons one_pre nil))).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - replace (pos_pre + 3) with ((pos_pre + 1) + 1 + 1) by lia.
    replace (prefix ++ five_pre :: one_pre :: one_pre :: nil)
      with (((prefix ++ five_pre :: nil) ++ one_pre :: nil) ++ one_pre :: nil)
      by (repeat rewrite <- app_assoc; reflexivity).
    cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_cons, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  pre_process.
  Exists (cons five_pre (cons one_pre nil)).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - replace (pos_pre + 2) with (pos_pre + 1 + 1) by lia.
    replace (prefix ++ five_pre :: one_pre :: nil)
      with ((prefix ++ five_pre :: nil) ++ one_pre :: nil)
      by (rewrite <- app_assoc; reflexivity).
    cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  pre_process.
  Exists (cons five_pre nil).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  pre_process.
  Exists (cons one_pre (cons five_pre nil)).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - replace (pos_pre + 2) with (pos_pre + 1 + 1) by lia.
    replace (prefix ++ one_pre :: five_pre :: nil)
      with ((prefix ++ one_pre :: nil) ++ five_pre :: nil)
      by (rewrite <- app_assoc; reflexivity).
    cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  pre_process.
  Exists (cons one_pre (cons one_pre (cons one_pre nil))).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - replace (pos_pre + 3) with ((pos_pre + 1) + 1 + 1) by lia.
    replace (prefix ++ one_pre :: one_pre :: one_pre :: nil)
      with (((prefix ++ one_pre :: nil) ++ one_pre :: nil) ++ one_pre :: nil)
      by (repeat rewrite <- app_assoc; reflexivity).
    cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_cons, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  pre_process.
  Exists (cons one_pre (cons one_pre nil)).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - replace (pos_pre + 2) with (pos_pre + 1 + 1) by lia.
    replace (prefix ++ one_pre :: one_pre :: nil)
      with ((prefix ++ one_pre :: nil) ++ one_pre :: nil)
      by (rewrite <- app_assoc; reflexivity).
    cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  pre_process.
  Exists (cons one_pre nil).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  pre_process.
  Exists (@nil Z).
  unfold roman_digit, roman_digit_list.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_1 : p156_int_to_mini_romank_entail_wit_1_1.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_2 : p156_int_to_mini_romank_entail_wit_1_2.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_2 : p156_int_to_mini_romank_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_3 : p156_int_to_mini_romank_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_entail_wit_4 : p156_int_to_mini_romank_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Proof. Admitted. 
