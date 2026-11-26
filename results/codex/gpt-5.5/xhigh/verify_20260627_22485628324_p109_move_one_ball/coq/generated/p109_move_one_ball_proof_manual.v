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
From SimpleC.EE.CAV.verify_20260627_22485628324_p109_move_one_ball Require Import p109_move_one_ball_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p109_move_one_ball.
Local Open Scope sac.

Lemma proof_of_p109_move_one_ball_safety_wit_5 : p109_move_one_ball_safety_wit_5.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    destruct H5 as [Hprefix _];
    assert (1 <= i < Zlength input_l) as Hi_range by lia;
    specialize (Hprefix i Hi_range);
    rewrite <- H8 in Hprefix;
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct H4 as [_ [Hcyclic _]].
    assert (Hcyclic_eq : cyclic_descents input_l = num + 1).
    {
      unfold cyclic_descents.
      rewrite <- H2.
      rewrite <- H6.
      destruct (Z.ltb_spec (Znth 0 input_l 0)
                            (Znth (arr_size_pre - 1) input_l 0)); lia.
    }
    rewrite <- Hcyclic_eq.
    lia.
  - dump_pre_spatial.
    destruct H4 as [_ [Hcyclic _]].
    assert (Hcyclic_eq : cyclic_descents input_l = num + 1).
    {
      unfold cyclic_descents.
      rewrite <- H2.
      rewrite <- H6.
      destruct (Z.ltb_spec (Znth 0 input_l 0)
                            (Znth (arr_size_pre - 1) input_l 0)); lia.
    }
    rewrite <- Hcyclic_eq.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2 : p109_move_one_ball_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    replace i with arr_size_pre in H7 by lia.
    exact H7.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_3_1 : p109_move_one_ball_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hstep :
      count_descents_prefix (i + 1) input_l =
      count_descents_prefix i input_l +
      (if Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0)
       then 1 else 0)).
    {
      unfold count_descents_prefix.
      replace (Z.to_nat (i + 1)) with (S (S (Z.to_nat (i - 1)))) by lia.
      replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia.
      cbn [count_descents_prefix_nat].
      replace (Z.of_nat (S (Z.to_nat (i - 1)))) with i
        by (rewrite Nat2Z.inj_succ; rewrite Z2Nat.id by lia; lia).
      reflexivity.
    }
    rewrite Hstep.
    rewrite <- H8.
    destruct (Z.ltb_spec (Znth i input_l 0)
                          (Znth (i - 1) input_l 0)); lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_3_2 : p109_move_one_ball_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hstep :
      count_descents_prefix (i + 1) input_l =
      count_descents_prefix i input_l +
      (if Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0)
       then 1 else 0)).
    {
      unfold count_descents_prefix.
      replace (Z.to_nat (i + 1)) with (S (S (Z.to_nat (i - 1)))) by lia.
      replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia.
      cbn [count_descents_prefix_nat].
      replace (Z.of_nat (S (Z.to_nat (i - 1)))) with i
        by (rewrite Nat2Z.inj_succ; rewrite Z2Nat.id by lia; lia).
      reflexivity.
    }
    rewrite Hstep.
    rewrite <- H8.
    destruct (Z.ltb_spec (Znth i input_l 0)
                          (Znth (i - 1) input_l 0)); lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_4_1 : p109_move_one_ball_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcyclic_eq : cyclic_descents input_l = num + 1).
    {
      unfold cyclic_descents.
      rewrite <- H2.
      rewrite <- H6.
      destruct (Z.ltb_spec (Znth 0 input_l 0)
                            (Znth (arr_size_pre - 1) input_l 0)); lia.
    }
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_4_2 : p109_move_one_ball_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcyclic_eq : cyclic_descents input_l = num).
    {
      unfold cyclic_descents.
      rewrite <- H2.
      rewrite <- H6.
      destruct (Z.ltb_spec (Znth 0 input_l 0)
                            (Znth (arr_size_pre - 1) input_l 0)); lia.
    }
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    right.
    split; [reflexivity | rewrite <- H6; lia].
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    left.
    split; [reflexivity | rewrite <- H6; lia].
Qed.
