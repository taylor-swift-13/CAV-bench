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
From SimpleC.EE.CAV.verify_20260720_23080417914_p109_move_one_ball Require Import p109_move_one_ball_goal.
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
  split_pures.
  - dump_pre_spatial.
    match goal with H : descents_int_range input_l |- _ => destruct H as [Hf [Hc _]] end.
    assert (Hb : INT_MIN <= count_descents_prefix i input_l + 1 <= INT_MAX) by (apply Hf; lia).
    lia.
  - dump_pre_spatial.
    match goal with H : descents_int_range input_l |- _ => destruct H as [Hf [Hc _]] end.
    assert (Hb : INT_MIN <= count_descents_prefix i input_l + 1 <= INT_MAX) by (apply Hf; lia).
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with H : descents_int_range input_l |- _ => destruct H as [Hf [Hc _]] end.
    assert (Hi : i = arr_size_pre) by lia.
    assert (Hilen : i = Zlength input_l) by lia.
    match goal with H : Znth (arr_size_pre - 1) input_l 0 > Znth 0 input_l 0 |- _ => rewrite <- Hi in H end.
    unfold cyclic_descents in Hc.
    rewrite <- Hilen in Hc.
    assert (Hif : (if Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0) then 1 else 0) = 1).
    { destruct (Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0)) eqn:Heq; [reflexivity|].
      exfalso. apply Z.ltb_ge in Heq. lia. }
    rewrite Hif in Hc.
    lia.
  - dump_pre_spatial.
    match goal with H : descents_int_range input_l |- _ => destruct H as [Hf [Hc _]] end.
    assert (Hi : i = arr_size_pre) by lia.
    assert (Hilen : i = Zlength input_l) by lia.
    match goal with H : Znth (arr_size_pre - 1) input_l 0 > Znth 0 input_l 0 |- _ => rewrite <- Hi in H end.
    unfold cyclic_descents in Hc.
    rewrite <- Hilen in Hc.
    assert (Hif : (if Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0) then 1 else 0) = 1).
    { destruct (Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0)) eqn:Heq; [reflexivity|].
      exfalso. apply Z.ltb_ge in Heq. lia. }
    rewrite Hif in Hc.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_1 : p109_move_one_ball_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hi0 : 0 <= i) by lia.
      unfold count_descents_prefix.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by exact Hi0.
      destruct (Z.to_nat i) as [|m] eqn:Hm.
      * exfalso. assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
        rewrite Hm in Hzi. simpl in Hzi. lia.
      * assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
        rewrite Hm in Hzi.
        assert (Hznth : Z.of_nat (S m) = i) by exact Hzi.
        assert (Hred : count_descents_prefix_nat (S (S m)) input_l =
          count_descents_prefix_nat (S m) input_l +
          (if Z.ltb (Znth (Z.of_nat (S m)) input_l 0) (Znth (Z.of_nat (S m) - 1) input_l 0) then 1 else 0)).
        { reflexivity. }
        rewrite Hred. rewrite Hznth.
        assert (Hif : (if Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) then 1 else 0) = 1).
        { destruct (Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0)) eqn:Heq; [reflexivity|].
          exfalso. apply Z.ltb_ge in Heq. lia. }
        rewrite Hif.
        replace (count_descents_prefix_nat (S m) input_l) with (count_descents_prefix i input_l).
        2: { unfold count_descents_prefix. rewrite Hm. reflexivity. }
        lia.
    + dump_pre_spatial.
      match goal with H : descents_int_range input_l |- _ => exact H end.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hi0 : 0 <= i) by lia.
      unfold count_descents_prefix.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by exact Hi0.
      destruct (Z.to_nat i) as [|m] eqn:Hm.
      * exfalso. assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
        rewrite Hm in Hzi. simpl in Hzi. lia.
      * assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
        rewrite Hm in Hzi.
        assert (Hznth : Z.of_nat (S m) = i) by exact Hzi.
        assert (Hred : count_descents_prefix_nat (S (S m)) input_l =
          count_descents_prefix_nat (S m) input_l +
          (if Z.ltb (Znth (Z.of_nat (S m)) input_l 0) (Znth (Z.of_nat (S m) - 1) input_l 0) then 1 else 0)).
        { reflexivity. }
        rewrite Hred. rewrite Hznth.
        assert (Hif : (if Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) then 1 else 0) = 0).
        { destruct (Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0)) eqn:Heq; [|reflexivity].
          exfalso. apply Z.ltb_lt in Heq. lia. }
        rewrite Hif.
        replace (count_descents_prefix_nat (S m) input_l) with (count_descents_prefix i input_l).
        2: { unfold count_descents_prefix. rewrite Hm. reflexivity. }
        lia.
    + dump_pre_spatial.
      match goal with H : descents_int_range input_l |- _ => exact H end.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hi : i = arr_size_pre) by lia.
    assert (Hilen : i = Zlength input_l) by lia.
    match goal with H : Znth (arr_size_pre - 1) input_l 0 <= Znth 0 input_l 0 |- _ => rewrite <- Hi in H end.
    unfold problem_109_spec. right. split. reflexivity.
    unfold cyclic_descents.
    rewrite <- Hilen.
    assert (Hif : (if Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0) then 1 else 0) = 0).
    { destruct (Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0)) eqn:Heq; [|reflexivity].
      exfalso. apply Z.ltb_lt in Heq. lia. }
    rewrite Hif. lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hi : i = arr_size_pre) by lia.
    assert (Hilen : i = Zlength input_l) by lia.
    match goal with H : Znth (arr_size_pre - 1) input_l 0 > Znth 0 input_l 0 |- _ => rewrite <- Hi in H end.
    unfold problem_109_spec. right. split. reflexivity.
    unfold cyclic_descents.
    rewrite <- Hilen.
    assert (Hif : (if Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0) then 1 else 0) = 1).
    { destruct (Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0)) eqn:Heq; [reflexivity|].
      exfalso. apply Z.ltb_ge in Heq. lia. }
    rewrite Hif. lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_3 : p109_move_one_ball_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hi : i = arr_size_pre) by lia.
    assert (Hilen : i = Zlength input_l) by lia.
    match goal with H : Znth (arr_size_pre - 1) input_l 0 <= Znth 0 input_l 0 |- _ => rewrite <- Hi in H end.
    unfold problem_109_spec. left. split. reflexivity.
    unfold cyclic_descents.
    rewrite <- Hilen.
    assert (Hif : (if Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0) then 1 else 0) = 0).
    { destruct (Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0)) eqn:Heq; [|reflexivity].
      exfalso. apply Z.ltb_lt in Heq. lia. }
    rewrite Hif. lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_4 : p109_move_one_ball_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hi : i = arr_size_pre) by lia.
    assert (Hilen : i = Zlength input_l) by lia.
    match goal with H : Znth (arr_size_pre - 1) input_l 0 > Znth 0 input_l 0 |- _ => rewrite <- Hi in H end.
    unfold problem_109_spec. left. split. reflexivity.
    unfold cyclic_descents.
    rewrite <- Hilen.
    assert (Hif : (if Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0) then 1 else 0) = 1).
    { destruct (Z.ltb (Znth 0 input_l 0) (Znth (i - 1) input_l 0)) eqn:Heq; [reflexivity|].
      exfalso. apply Z.ltb_ge in Heq. lia. }
    rewrite Hif. lia.
Qed.
