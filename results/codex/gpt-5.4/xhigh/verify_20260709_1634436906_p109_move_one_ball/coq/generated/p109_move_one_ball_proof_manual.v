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
From SimpleC.EE.CAV.verify_20260709_1634436906_p109_move_one_ball Require Import p109_move_one_ball_goal.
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
  unfold descents_int_range in H9.
  destruct H9 as [Hrange [_ _]].
  split_pures.
  - dump_pre_spatial.
    assert (HiRange : 1 <= i < Zlength input_l) by (rewrite <- H3; lia).
    specialize (Hrange i HiRange).
    lia.
  - dump_pre_spatial.
    assert (HiRange : 1 <= i < Zlength input_l) by (rewrite <- H3; lia).
    specialize (Hrange i HiRange).
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_11 : p109_move_one_ball_safety_wit_11.
Proof.
  pre_process.
  unfold descents_int_range in H5.
  destruct H5 as [_ [Hcyc _]].
  assert (Hltb : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
  {
    apply Z.ltb_lt.
    rewrite <- H2.
    lia.
  }
  rewrite H2 in H6.
  split_pures.
  - dump_pre_spatial.
    unfold cyclic_descents in Hcyc.
    rewrite Hltb in Hcyc.
    rewrite <- H6 in Hcyc.
    lia.
  - dump_pre_spatial.
    unfold cyclic_descents in Hcyc.
    rewrite Hltb in Hcyc.
    rewrite <- H6 in Hcyc.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof.
  pre_process.
  Exists (sublist 0 1 input_l).
  Exists (sublist 1 (Zlength input_l) input_l).
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      rewrite <- (sublist_self input_l (Zlength input_l)) at 1 by reflexivity.
      rewrite (sublist_split 0 (Zlength input_l) 1 input_l) by lia.
      reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_sublist0 by (rewrite <- H1; lia).
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold count_descents_prefix.
      reflexivity.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_1 : p109_move_one_ball_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      unfold count_descents_prefix in H10 |- *.
      rewrite Z2Nat.inj_add by lia.
      destruct (Z.to_nat i) as [|n] eqn:HiNat.
      * pose proof (f_equal Z.of_nat HiNat) as Hnat.
        rewrite Z2Nat.id in Hnat by lia.
        simpl in Hnat.
        lia.
      * assert (Hi : i = Z.of_nat (S n)).
        {
          pose proof (f_equal Z.of_nat HiNat) as Hnat.
          rewrite Z2Nat.id in Hnat by lia.
          exact Hnat.
        }
        simpl.
        change (Pos.to_nat 1) with 1%nat in *.
        replace (n + 1)%nat with (S n) in * by lia.
        rewrite Hi in H.
        match goal with
        | |- context [Z.ltb ?x ?y] =>
            assert (Hltb : Z.ltb x y = true) by (apply Z.ltb_lt; lia);
            rewrite Hltb
        end.
        lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      unfold count_descents_prefix in H10 |- *.
      rewrite Z2Nat.inj_add by lia.
      destruct (Z.to_nat i) as [|n] eqn:HiNat.
      * pose proof (f_equal Z.of_nat HiNat) as Hnat.
        rewrite Z2Nat.id in Hnat by lia.
        simpl in Hnat.
        lia.
      * assert (Hi : i = Z.of_nat (S n)).
        {
          pose proof (f_equal Z.of_nat HiNat) as Hnat.
          rewrite Z2Nat.id in Hnat by lia.
          exact Hnat.
        }
        simpl.
        change (Pos.to_nat 1) with 1%nat in *.
        replace (n + 1)%nat with (S n) in * by lia.
        rewrite Hi in H.
        match goal with
        | |- context [Z.ltb ?x ?y] =>
            assert (Hltb : Z.ltb x y = false) by (apply Z.ltb_ge; lia);
            rewrite Hltb
        end.
        lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_3 : p109_move_one_ball_entail_wit_3.
Proof.
  pre_process.
  Exists (sublist 0 (i + 1) input_l).
  Exists (sublist (i + 1) (Zlength input_l) input_l).
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      rewrite <- (sublist_self input_l (Zlength input_l)) at 1 by reflexivity.
      rewrite (sublist_split 0 (Zlength input_l) (i + 1) input_l) by lia.
      reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_sublist0 by (rewrite <- H1; lia).
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_4 : p109_move_one_ball_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      assert (Hi : i = arr_size_pre) by lia.
      rewrite Hi in H9.
      exact H9.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_5 : p109_move_one_ball_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      rewrite H2 in H6.
      unfold cyclic_descents.
      assert (Hltb : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
      {
        apply Z.ltb_lt.
        rewrite <- H2.
        lia.
      }
      rewrite Hltb.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_6 : p109_move_one_ball_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      rewrite H2 in H6.
      unfold cyclic_descents.
      assert (Hltb : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = false).
      {
        apply Z.ltb_ge.
        rewrite <- H2.
        lia.
      }
      rewrite Hltb.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_7_1 : p109_move_one_ball_entail_wit_7_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_109_spec.
      left.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_7_2 : p109_move_one_ball_entail_wit_7_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_109_spec.
      left.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_8_1 : p109_move_one_ball_entail_wit_8_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_109_spec.
      right.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_8_2 : p109_move_one_ball_entail_wit_8_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_109_spec.
      right.
      lia.
Qed.
