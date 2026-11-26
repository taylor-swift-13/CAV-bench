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
From SimpleC.EE.CAV.verify_20260618_18165819336_p109_move_one_ball Require Import p109_move_one_ball_goal.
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
  repeat match goal with
  | H: descents_int_range _ |- _ => destruct H as [Hprefix [Hcyc _]]
  end.
  subst num.
  split_pures; dump_pre_spatial.
  - specialize (Hprefix i). lia.
  - specialize (Hprefix i). lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  repeat match goal with
  | H: descents_int_range _ |- _ => destruct H as [_ [Hcyc _]]
  end.
  subst num.
  assert (Hltb: Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
  {
    apply Z.ltb_lt.
    rewrite <- H2.
    lia.
  }
  assert (Hcyc_eq: cyclic_descents input_l = count_descents_prefix arr_size_pre input_l + 1).
  {
    unfold cyclic_descents.
    rewrite H2.
    rewrite Hltb.
    lia.
  }
  split_pures; dump_pre_spatial; rewrite <- Hcyc_eq; lia.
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
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst num.
      assert (i = arr_size_pre) by lia.
      subst i.
      reflexivity.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_3_1 : p109_move_one_ball_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst num.
      unfold count_descents_prefix.
      rewrite Z2Nat.inj_add by lia.
      destruct (Z.to_nat i) as [|[|n]] eqn:Hni.
      * apply (f_equal Z.of_nat) in Hni.
        simpl in Hni.
        rewrite Z2Nat.id in Hni by lia.
        lia.
      * simpl.
        destruct (Znth 1 input_l 0 <? Znth (1 - 1) input_l 0) eqn:Hcmp; cbn.
        { cbn in Hcmp. rewrite Hcmp. reflexivity. }
        { cbn in Hcmp. rewrite Hcmp. apply Z.ltb_ge in Hcmp. lia. }
      * simpl.
        destruct (Znth (Z.of_nat (S n)) input_l 0 <? Znth (Z.of_nat (S n) - 1) input_l 0) eqn:Hcmp; cbn.
        { rewrite Hcmp. reflexivity. }
        { rewrite Hcmp. apply Z.ltb_ge in Hcmp. lia. }
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_3_2 : p109_move_one_ball_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst num.
      unfold count_descents_prefix.
      rewrite Z2Nat.inj_add by lia.
      destruct (Z.to_nat i) as [|[|n]] eqn:Hni.
      * apply (f_equal Z.of_nat) in Hni.
        simpl in Hni.
        rewrite Z2Nat.id in Hni by lia.
        lia.
      * simpl.
        destruct (Znth 1 input_l 0 <? Znth (1 - 1) input_l 0) eqn:Hcmp; cbn.
        { cbn in Hcmp. rewrite Hcmp. apply Z.ltb_lt in Hcmp. lia. }
        { cbn in Hcmp. rewrite Hcmp. reflexivity. }
      * simpl.
        destruct (Znth (Z.of_nat (S n)) input_l 0 <? Znth (Z.of_nat (S n) - 1) input_l 0) eqn:Hcmp; cbn.
        { rewrite Hcmp. apply Z.ltb_lt in Hcmp. lia. }
        { rewrite Hcmp. reflexivity. }
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_4_1 : p109_move_one_ball_entail_wit_4_1.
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
    + dump_pre_spatial.
      subst num.
      unfold cyclic_descents.
      rewrite H2.
      rewrite Z.ltb_lt by (rewrite <- H2; lia).
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_4_2 : p109_move_one_ball_entail_wit_4_2.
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
    + dump_pre_spatial.
      subst num.
      unfold cyclic_descents.
      rewrite H2.
      rewrite Z.ltb_ge by (rewrite <- H2; lia).
      lia.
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
      unfold problem_109_spec.
      left.
      split; lia.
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
      unfold problem_109_spec.
      right.
      split; lia.
Qed.
