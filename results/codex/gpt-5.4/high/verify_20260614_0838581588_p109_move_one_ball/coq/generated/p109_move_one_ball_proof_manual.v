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
From SimpleC.EE.CAV.verify_20260614_0838581588_p109_move_one_ball Require Import p109_move_one_ball_goal.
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
    assert (1 <= i < Zlength input_l) by lia.
    destruct H5 as [Hrange _].
    specialize (Hrange i H9).
    rewrite H8.
    lia.
  - dump_pre_spatial.
    assert (1 <= i < Zlength input_l) by lia.
    destruct H5 as [Hrange _].
    specialize (Hrange i H9).
    rewrite H8.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct H4 as [_ [Hcyc _]].
    unfold cyclic_descents in Hcyc.
    assert (Hltb : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
    { rewrite H2 in H. apply Z.ltb_lt. lia. }
    rewrite Hltb in Hcyc.
    rewrite H6.
    rewrite H2.
    lia.
  - dump_pre_spatial.
    destruct H4 as [_ [Hcyc _]].
    unfold cyclic_descents in Hcyc.
    assert (Hltb : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
    { rewrite H2 in H. apply Z.ltb_lt. lia. }
    rewrite Hltb in Hcyc.
    rewrite H6.
    rewrite H2.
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
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite H8.
    unfold count_descents_prefix at 1 2.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2: {
      rewrite Z2Nat.inj_add by lia.
      simpl.
      lia.
    }
    destruct (Z.to_nat i) as [|k] eqn:Hi; [lia|].
    simpl.
    assert (HiZ : i = Z.pos (Pos.of_succ_nat k)).
    { rewrite <- (Z2Nat.id i) at 1 by lia. rewrite Hi. reflexivity. }
    assert (Hpred_term :
      (match Pos.of_succ_nat k with
       | (p~1)%positive => Z.pos p~0
       | (p~0)%positive => Z.pos (Pos.pred_double p)
       | 1%positive => 0
       end) = Z.of_nat k).
    {
      destruct k as [|k']; simpl.
      - reflexivity.
      - change
          ((match Pos.succ (Pos.of_succ_nat k') with
            | (p~1)%positive => Z.pos p~0
            | (p~0)%positive => Z.pos (Pos.pred_double p)
            | 1%positive => 0
            end) = Z.pos (Pos.of_succ_nat k')).
        destruct (Pos.of_succ_nat k') as [p | p |].
        + simpl. rewrite Pos.pred_double_succ. reflexivity.
        + simpl. reflexivity.
        + simpl. reflexivity.
    }
    assert (Hpred :
      (match Pos.of_succ_nat k with
       | (p~1)%positive => Z.pos p~0
       | (p~0)%positive => Z.pos (Pos.pred_double p)
       | 1%positive => 0
       end) = i - 1).
    {
      assert (HiNat : Z.of_nat (S k) = i).
      { rewrite <- Hi. rewrite Z2Nat.id by lia. reflexivity. }
      rewrite Hpred_term.
      lia.
    }
    assert (Hltb :
      Z.ltb (Znth (Z.pos (Pos.of_succ_nat k)) input_l 0)
            (Znth
               (match Pos.of_succ_nat k with
                | (p~1)%positive => Z.pos p~0
                | (p~0)%positive => Z.pos (Pos.pred_double p)
                | 1%positive => 0
                end) input_l 0) = true).
    {
      rewrite Hpred.
      rewrite <- HiZ.
      apply Z.ltb_lt.
      exact H.
    }
    rewrite Hltb.
    reflexivity.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite H8.
    unfold count_descents_prefix at 1 2.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2: {
      rewrite Z2Nat.inj_add by lia.
      simpl.
      lia.
    }
    destruct (Z.to_nat i) as [|k] eqn:Hi; [lia|].
    simpl.
    assert (HiZ : i = Z.pos (Pos.of_succ_nat k)).
    { rewrite <- (Z2Nat.id i) at 1 by lia. rewrite Hi. reflexivity. }
    assert (Hpred_term :
      (match Pos.of_succ_nat k with
       | (p~1)%positive => Z.pos p~0
       | (p~0)%positive => Z.pos (Pos.pred_double p)
       | 1%positive => 0
       end) = Z.of_nat k).
    {
      destruct k as [|k']; simpl.
      - reflexivity.
      - change
          ((match Pos.succ (Pos.of_succ_nat k') with
            | (p~1)%positive => Z.pos p~0
            | (p~0)%positive => Z.pos (Pos.pred_double p)
            | 1%positive => 0
            end) = Z.pos (Pos.of_succ_nat k')).
        destruct (Pos.of_succ_nat k') as [p | p |].
        + simpl. rewrite Pos.pred_double_succ. reflexivity.
        + simpl. reflexivity.
        + simpl. reflexivity.
    }
    assert (Hpred :
      (match Pos.of_succ_nat k with
       | (p~1)%positive => Z.pos p~0
       | (p~0)%positive => Z.pos (Pos.pred_double p)
       | 1%positive => 0
       end) = i - 1).
    {
      assert (HiNat : Z.of_nat (S k) = i).
      { rewrite <- Hi. rewrite Z2Nat.id by lia. reflexivity. }
      rewrite Hpred_term.
      lia.
    }
    assert (Hltb :
      Z.ltb (Znth (Z.pos (Pos.of_succ_nat k)) input_l 0)
            (Znth
               (match Pos.of_succ_nat k with
                | (p~1)%positive => Z.pos p~0
                | (p~0)%positive => Z.pos (Pos.pred_double p)
                | 1%positive => 0
                end) input_l 0) = false).
    {
      rewrite Hpred.
      rewrite <- HiZ.
      apply Z.ltb_ge.
      lia.
    }
    rewrite Hltb.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_3 : p109_move_one_ball_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption.
    + lia.
    + assert (i = arr_size_pre) by lia.
      subst i.
      assumption.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_4_1 : p109_move_one_ball_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold cyclic_descents.
    assert (Hltb : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
    { rewrite H2 in H. apply Z.ltb_lt. lia. }
    rewrite Hltb.
    rewrite H6.
    rewrite H2.
    reflexivity.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_4_2 : p109_move_one_ball_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold cyclic_descents.
    assert (Hltb : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = false).
    { rewrite H2 in H. apply Z.ltb_ge. lia. }
    rewrite Hltb.
    rewrite H6.
    rewrite H2.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_5 : p109_move_one_ball_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold problem_109_spec.
    left.
    split; lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_6 : p109_move_one_ball_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold problem_109_spec.
    right.
    split; lia.
Qed.
