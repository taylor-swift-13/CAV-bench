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
From SimpleC.EE.CAV.verify_20260616_00001723745_p109_move_one_ball Require Import p109_move_one_ball_goal.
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
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  unfold descents_int_range in H5.
  pose proof (proj1 H5) as Hprefix.
  pose proof (Hprefix i) as Hi.
  assert (1 <= i < Zlength input_l) as Hidx by (rewrite Hlen; lia).
  specialize (Hi Hidx).
  split_pures; dump_pre_spatial; subst num; lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  unfold descents_int_range in H6.
  pose proof (proj1 (proj2 H6)) as Hcyclic.
  assert (
    Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true
  ) as Hltb.
  { apply Z.ltb_lt. rewrite <- H2. lia. }
  unfold cyclic_descents in Hcyclic.
  rewrite Hltb in Hcyclic.
  rewrite <- H2 in Hcyclic.
  split_pures; dump_pre_spatial; subst num; lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_1 : p109_move_one_ball_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  subst num.
  unfold count_descents_prefix at 2.
  rewrite Z2Nat.inj_add by lia.
  replace (Z.to_nat 1) with 1%nat by reflexivity.
  remember (Z.to_nat i) as ni eqn:Hni.
  destruct ni as [|ni'].
  - apply (f_equal Z.of_nat) in Hni. rewrite Z2Nat.id in Hni by lia. simpl in Hni. lia.
  - rewrite Nat.add_1_r. simpl.
    assert (Z.of_nat (S ni') = i) as Hi by (rewrite Hni; apply Z2Nat.id; lia).
    unfold count_descents_prefix at 1.
    rewrite <- Hni. simpl.
    change
      (if
        Znth (Z.pos (Pos.of_succ_nat ni')) input_l 0 <?
        Znth
          match Pos.of_succ_nat ni' with
          | (p~1)%positive => Z.pos p~0
          | (p~0)%positive => Z.pos (Pos.pred_double p)
          | 1%positive => 0
          end input_l 0
       then 1
       else 0)
      with
      (if Znth (Z.of_nat (S ni')) input_l 0 <? Znth (Z.of_nat (S ni') - 1) input_l 0 then 1 else 0).
    rewrite <- Hi in H.
    assert (
      (if Znth (Z.of_nat (S ni')) input_l 0 <? Znth (Z.of_nat (S ni') - 1) input_l 0
       then 1 else 0) = 1
    ) as Hif.
    { apply Z.ltb_lt in H. rewrite H. reflexivity. }
    rewrite Hif. lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  subst num.
  unfold count_descents_prefix at 2.
  rewrite Z2Nat.inj_add by lia.
  replace (Z.to_nat 1) with 1%nat by reflexivity.
  remember (Z.to_nat i) as ni eqn:Hni.
  destruct ni as [|ni'].
  - apply (f_equal Z.of_nat) in Hni. rewrite Z2Nat.id in Hni by lia. simpl in Hni. lia.
  - rewrite Nat.add_1_r. simpl.
    assert (Z.of_nat (S ni') = i) as Hi by (rewrite Hni; apply Z2Nat.id; lia).
    unfold count_descents_prefix at 1.
    rewrite <- Hni. simpl.
    change
      (if
        Znth (Z.pos (Pos.of_succ_nat ni')) input_l 0 <?
        Znth
          match Pos.of_succ_nat ni' with
          | (p~1)%positive => Z.pos p~0
          | (p~0)%positive => Z.pos (Pos.pred_double p)
          | 1%positive => 0
          end input_l 0
       then 1
       else 0)
      with
      (if Znth (Z.of_nat (S ni')) input_l 0 <? Znth (Z.of_nat (S ni') - 1) input_l 0 then 1 else 0).
    rewrite <- Hi in H.
    assert (
      (if Znth (Z.of_nat (S ni')) input_l 0 <? Znth (Z.of_nat (S ni') - 1) input_l 0
       then 1 else 0) = 0
    ) as Hif.
    { assert (Znth (Z.of_nat (S ni') - 1) input_l 0 <= Znth (Z.of_nat (S ni')) input_l 0) as Hge by lia.
      apply Z.ltb_ge in Hge. rewrite Hge. reflexivity. }
    rewrite Hif. lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_3 : p109_move_one_ball_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  assert (i = arr_size_pre) by lia.
  subst i.
  assumption.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_109_spec, cyclic_descents.
  right. split; [reflexivity|].
  rewrite H3 in H0.
  rewrite H3 in H6.
  rewrite <- H6.
  assert (Znth (Zlength input_l - 1) input_l 0 <= Znth 0 input_l 0) by lia.
  apply Z.ltb_ge in H8.
  rewrite H8.
  lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_109_spec, cyclic_descents.
  right. split; [reflexivity|].
  rewrite H3 in H0.
  rewrite H3 in H6.
  rewrite <- H6.
  assert (Znth 0 input_l 0 <? Znth (Zlength input_l - 1) input_l 0 = true) as Hltb.
  { apply Z.ltb_lt. lia. }
  rewrite Hltb.
  lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_3 : p109_move_one_ball_return_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold problem_109_spec, cyclic_descents.
  left. split; [reflexivity|].
  rewrite H3 in H0.
  rewrite H3 in H6.
  rewrite <- H6.
  assert (Znth (Zlength input_l - 1) input_l 0 <= Znth 0 input_l 0) by lia.
  apply Z.ltb_ge in H8.
  rewrite H8.
  lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_4 : p109_move_one_ball_return_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold problem_109_spec, cyclic_descents.
  left. split; [reflexivity|].
  rewrite H3 in H0.
  rewrite H3 in H6.
  rewrite <- H6.
  assert (Znth 0 input_l 0 <? Znth (Zlength input_l - 1) input_l 0 = true) as Hltb.
  { apply Z.ltb_lt. lia. }
  rewrite Hltb.
  lia.
Qed.
