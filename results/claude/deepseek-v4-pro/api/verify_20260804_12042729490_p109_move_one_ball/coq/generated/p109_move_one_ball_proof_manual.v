Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260804_12042729490_p109_move_one_ball Require Import p109_move_one_ball_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p109_move_one_ball.
Local Open Scope sac.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_1 : p109_move_one_ball_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr arr_size input_l).
  - split_pures.
    all: dump_pre_spatial.
    all: int_auto.
    all: try lia.
    all: try (unfold count_descents_prefix;
      rewrite Z2Nat.inj_add by lia; simpl;
      rewrite Z2Nat.id by lia;
      unfold count_descents_prefix_nat; fold count_descents_prefix_nat;
      rewrite Z2Nat.id by lia;
      rewrite Z.ltb_lt; lia).
    all: try (rewrite Z.ltb_nlt; reflexivity).
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr arr_size input_l).
  - split_pures.
    all: dump_pre_spatial.
    all: int_auto.
    all: try lia.
    all: try (unfold count_descents_prefix;
      rewrite Z2Nat.inj_add by lia; simpl;
      rewrite Z2Nat.id by lia;
      unfold count_descents_prefix_nat; fold count_descents_prefix_nat;
      rewrite Z2Nat.id by lia;
      rewrite Z.ltb_nlt; reflexivity).
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial.
    all: int_auto.
    all: try lia.
    all: try (unfold problem_109_spec; right; split; [reflexivity|];
      unfold cyclic_descents; rewrite Z.ltb_nlt; lia).
    all: try (unfold problem_109_spec; left; split; [reflexivity|];
      unfold cyclic_descents; rewrite Z.ltb_lt; lia).
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial.
    all: int_auto.
    all: try lia.
    all: try (unfold problem_109_spec; right; split; [reflexivity|];
      unfold cyclic_descents; rewrite Z.ltb_lt; lia).
    all: try (unfold problem_109_spec; left; split; [reflexivity|];
      unfold cyclic_descents; rewrite Z.ltb_nlt; lia).
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_3 : p109_move_one_ball_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial.
    all: int_auto.
    all: try lia.
    all: try (unfold problem_109_spec; left; split; [reflexivity|];
      unfold cyclic_descents; rewrite Z.ltb_nlt; lia).
    all: try (unfold problem_109_spec; right; split; [reflexivity|];
      unfold cyclic_descents; rewrite Z.ltb_lt; lia).
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_4 : p109_move_one_ball_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial.
    all: int_auto.
    all: try lia.
    all: try (unfold problem_109_spec; left; split; [reflexivity|];
      unfold cyclic_descents; rewrite Z.ltb_lt; lia).
    all: try (unfold problem_109_spec; right; split; [reflexivity|];
      unfold cyclic_descents; rewrite Z.ltb_nlt; lia).
Qed.