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
From SimpleC.EE.CAV.verify_20260621_03064420126_p109_move_one_ball Require Import p109_move_one_ball_goal.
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
  destruct H5 as [Hprefix_range [Hcyclic_range Hspec_bool]].
  specialize (Hprefix_range i).
  assert (Hidx : 1 <= i < Zlength input_l) by lia.
  specialize (Hprefix_range Hidx).
  subst num.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  destruct H5 as [Hprefix_range [Hcyclic_range Hspec_bool]].
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Hcyc :
    cyclic_descents input_l = count_descents_prefix arr_size_pre input_l + 1).
  {
    unfold cyclic_descents.
    rewrite <- H3.
    assert (Hltb :
      (Znth 0 input_l 0 <? Znth (arr_size_pre - 1) input_l 0) = true)
      by (apply Z.ltb_lt; lia).
    rewrite Hltb.
    reflexivity.
  }
  rewrite <- H6 in Hcyc.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_1 : p109_move_one_ball_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hdesc : descents_int_range input_l) by exact H5.
  destruct Hdesc as [Hprefix_range [Hcyclic_range Hspec_bool]].
  assert (Hnum1_range : INT_MIN <= num + 1 <= INT_MAX).
  {
    specialize (Hprefix_range i).
    assert (Hidx : 1 <= i < Zlength input_l) by lia.
    specialize (Hprefix_range Hidx).
    lia.
  }
  assert (Hstep : num + 1 = count_descents_prefix (i + 1) input_l).
  {
    subst num.
    unfold count_descents_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    destruct (Z.to_nat i) eqn:En.
    - lia.
    - simpl.
      destruct (Znth (Z.pos (Pos.of_succ_nat n)) input_l 0 <?
                Znth match Pos.of_succ_nat n with
                     | (p~1)%positive => Z.pos p~0
                     | (p~0)%positive => Z.pos (Pos.pred_double p)
                     | 1%positive => 0
                     end input_l 0) eqn:Hltb.
      + lia.
      + apply Z.ltb_ge in Hltb.
        replace (match Pos.of_succ_nat n with
                 | (p~1)%positive => Z.pos p~0
                 | (p~0)%positive => Z.pos (Pos.pred_double p)
                 | 1%positive => 0
                 end) with (Z.pos (Pos.of_succ_nat n) - 1) in Hltb
          by (destruct (Pos.of_succ_nat n); simpl; lia).
        rewrite !Zpos_P_of_succ_nat in Hltb.
        replace (Z.succ (Z.of_nat n)) with i in Hltb by lia.
        lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try exact H4; try exact H5; try exact Hstep.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hstep : num = count_descents_prefix (i + 1) input_l).
  {
    subst num.
    unfold count_descents_prefix.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    destruct (Z.to_nat i) eqn:En.
    - lia.
    - simpl.
      destruct (Znth (Z.pos (Pos.of_succ_nat n)) input_l 0 <?
                Znth match Pos.of_succ_nat n with
                     | (p~1)%positive => Z.pos p~0
                     | (p~0)%positive => Z.pos (Pos.pred_double p)
                     | 1%positive => 0
                     end input_l 0) eqn:Hltb.
      + apply Z.ltb_lt in Hltb.
        replace (match Pos.of_succ_nat n with
                 | (p~1)%positive => Z.pos p~0
                 | (p~0)%positive => Z.pos (Pos.pred_double p)
                 | 1%positive => 0
                 end) with (Z.pos (Pos.of_succ_nat n) - 1) in Hltb
          by (destruct (Pos.of_succ_nat n); simpl; lia).
        rewrite !Zpos_P_of_succ_nat in Hltb.
        replace (Z.succ (Z.of_nat n)) with i in Hltb by lia.
        lia.
      + lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try exact H4; try exact H5; try exact Hstep.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Hcyc : cyclic_descents input_l = num).
  {
    unfold cyclic_descents.
    rewrite <- H4.
    assert (Hltb :
      (Znth 0 input_l 0 <? Znth (arr_size_pre - 1) input_l 0) = false)
      by (apply Z.ltb_ge; lia).
    rewrite Hltb.
    rewrite <- H7.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    right.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Hcyc : cyclic_descents input_l = num + 1).
  {
    unfold cyclic_descents.
    rewrite <- H4.
    assert (Hltb :
      (Znth 0 input_l 0 <? Znth (arr_size_pre - 1) input_l 0) = true)
      by (apply Z.ltb_lt; lia).
    rewrite Hltb.
    rewrite <- H7.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    right.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_3 : p109_move_one_ball_return_wit_3.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Hcyc : cyclic_descents input_l = num).
  {
    unfold cyclic_descents.
    rewrite <- H4.
    assert (Hltb :
      (Znth 0 input_l 0 <? Znth (arr_size_pre - 1) input_l 0) = false)
      by (apply Z.ltb_ge; lia).
    rewrite Hltb.
    rewrite <- H7.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    left.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_4 : p109_move_one_ball_return_wit_4.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Hcyc : cyclic_descents input_l = num + 1).
  {
    unfold cyclic_descents.
    rewrite <- H4.
    assert (Hltb :
      (Znth 0 input_l 0 <? Znth (arr_size_pre - 1) input_l 0) = true)
      by (apply Z.ltb_lt; lia).
    rewrite Hltb.
    rewrite <- H7.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    left.
    lia.
Qed.
