Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260716_143415v_p022_filter_integers Require Import p022_filter_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p022_filter_integers.
Local Open Scope sac.

Lemma proof_of_p022_filter_integers_safety_wit_10_split_goal_1 :
  p022_filter_integers_safety_wit_10_split_goal_1.
Proof. pre_process. entailer!. Qed.

Lemma proof_of_p022_filter_integers_safety_wit_10_split_goal_2 :
  p022_filter_integers_safety_wit_10_split_goal_2.
Proof. pre_process. entailer!. Qed.

Lemma proof_of_p022_filter_integers_safety_wit_10 : p022_filter_integers_safety_wit_10.
Proof.
  pre_process.
  - exact (proof_of_p022_filter_integers_safety_wit_10_split_goal_1
      return_size_pre values_size_pre values_pre flat out_l out_size i done rest out_addr
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11).
  - exact (proof_of_p022_filter_integers_safety_wit_10_split_goal_2
      return_size_pre values_size_pre values_pre flat out_l out_size i done rest out_addr
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11).
Qed.

Lemma proof_of_p022_filter_integers_safety_wit_13_split_goal_1 :
  p022_filter_integers_safety_wit_13_split_goal_1.
Proof. pre_process. nia. Qed.

Lemma proof_of_p022_filter_integers_safety_wit_13_split_goal_2 :
  p022_filter_integers_safety_wit_13_split_goal_2.
Proof. pre_process. nia. Qed.

Lemma proof_of_p022_filter_integers_safety_wit_13 : p022_filter_integers_safety_wit_13.
Proof.
  pre_process.
  - exact (proof_of_p022_filter_integers_safety_wit_13_split_goal_1
      return_size_pre values_size_pre values_pre flat out_l out_size i done rest out_addr
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
  - exact (proof_of_p022_filter_integers_safety_wit_13_split_goal_2
      return_size_pre values_size_pre values_pre flat out_l out_size i done rest out_addr
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_p022_filter_integers_safety_wit_14_split_goal_1 :
  p022_filter_integers_safety_wit_14_split_goal_1.
Proof. pre_process. nia. Qed.

Lemma proof_of_p022_filter_integers_safety_wit_14_split_goal_2 :
  p022_filter_integers_safety_wit_14_split_goal_2.
Proof. pre_process. nia. Qed.

Lemma proof_of_p022_filter_integers_safety_wit_14 : p022_filter_integers_safety_wit_14.
Proof.
  pre_process.
  - exact (proof_of_p022_filter_integers_safety_wit_14_split_goal_1
      return_size_pre values_size_pre values_pre flat out_l out_size i done rest out_addr
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
  - exact (proof_of_p022_filter_integers_safety_wit_14_split_goal_2
      return_size_pre values_size_pre values_pre flat out_l out_size i done rest out_addr
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_p022_filter_integers_entail_wit_1 : p022_filter_integers_entail_wit_1.
Proof.
  left.
  intros.
  Exists out_l_2 (@nil Z) flat.
  entailer!.
  - rewrite Zlength_nil. lia.
  - unfold FilterIntegersFlat.
    exists (@nil (Z * Z)).
    simpl.
    rewrite Zsublist_nil by lia.
    auto.
Qed.

Lemma proof_of_p022_filter_integers_partial_solve_wit_1_aux : p022_filter_integers_partial_solve_wit_1_aux.
Proof.
  intros.
  entailer!.
Qed.
