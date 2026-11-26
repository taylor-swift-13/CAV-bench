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
From SimpleC.EE.CAV.verify_20260702_04262916602_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma Znth_app_l_0 : forall (A : Type) (l : list A) (i : Z) (d : A),
  0 <= i -> i < Zlength l -> Znth i (app l (cons d nil)) d = Znth i l d.
Proof.
  intros A l i d Hi Hlen.
  unfold Znth.
  assert (Hnat: (Z.to_nat i < length l)%nat).
  { apply Z2Nat.inj_lt; try lia. }
  rewrite nth_app_l; auto.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      left.
      lia.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists 0.
      assert (Hlen_pos: 0 < Zlength l) by (rewrite H0; lia).
      assert (Hlen_gt_1: 1 < Zlength l) by (rewrite H0; lia).
      split; [lia|].
      split.
      - rewrite H0. lia.
      - left.
        apply Znth_app_l_0 with (d := 0) in Hlen_pos as H0app;
          [| apply Hlen_pos].
        apply Znth_app_l_0 with (d := 0) in Hlen_gt_1 as H1app;
          [| apply Hlen_gt_1].
        rewrite H0app in H.
        rewrite H1app in H.
        assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists (i - 2).
      assert (Hi2_nonneg: 0 <= i - 2) by lia.
      split; [assumption|].
      split.
      - lia.
      - right. right.
        assert (Hi_range: i < Zlength l) by (rewrite H0; lia).
        assert (Hi1_range: i - 1 < Zlength l) by (rewrite H0; lia).
        apply Znth_app_l_0 with (d := 0) in Hi_range as Hiapp;
          [| apply Hi_range].
        apply Znth_app_l_0 with (d := 0) in Hi1_range as Hi1app;
          [| apply Hi1_range].
        rewrite Hiapp in H.
        rewrite Hi1app in H.
        assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      right.
      exists (i - 2).
      assert (Hi2_nonneg: 0 <= i - 2) by lia.
      split; [assumption|].
      split.
      - lia.
      - right. left.
        assert (Hi_range: i < Zlength l) by (rewrite H0; lia).
        assert (Hi2_range: i - 2 < Zlength l) by (rewrite H0; lia).
        apply Znth_app_l_0 with (d := 0) in Hi_range as Hiapp;
          [| apply Hi_range].
        apply Znth_app_l_0 with (d := 0) in Hi2_range as Hi2app;
          [| apply Hi2_range].
        rewrite Hiapp in H.
        rewrite Hi2app in H.
        symmetry. assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of.
      simpl.
      split.
      - assumption.
      - intros j Hj Hj2.
        assert (Hjlen: j + 2 < Zlength l) by (rewrite H0; assumption).
        assert (Hi_eq_len: i = len) by lia.
        rewrite Hi_eq_len in H2.
        unfold happy_prefix in H2.
        specialize (H2 (j + 2)).
        assert (Hj2k: 2 <= j + 2 < len) by lia.
        apply H2 in Hj2k.
        unfold happy_window_end in Hj2k.
        destruct Hj2k as [Hneq1 [Hneq2 Hneq3]].
        split; [| split]; assumption.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - (* Spatial: need to match (&"n") # Int |-> retval with (&"n") # Int |-> len *)
    (* We know retval = len from the pure facts *)
    sep_apply_l_atomic (pure_fact_entail (retval = len)).
    + dump_pre_spatial. assumption.
    + cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
      cancel (((&( "n" )) # Int |-> len)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k Hk. lia.
    + dump_pre_spatial.
      unfold happy_adjacent.
      simpl.
      assert (Hlen_pos: 0 < Zlength l) by (rewrite H0; lia).
      assert (Hlen_gt_1: 1 < Zlength l) by (rewrite H0; lia).
      apply Znth_app_l_0 with (d := 0) in Hlen_pos as H0app;
        [| apply Hlen_pos].
      apply Znth_app_l_0 with (d := 0) in Hlen_gt_1 as H1app;
        [| apply Hlen_gt_1].
      rewrite H0app in H.
      rewrite H1app in H.
      assumption.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k Hk.
      assert (Hk_cases: k < i \/ k = i) by lia.
      destruct Hk_cases.
      * apply H1. lia.
      * subst k.
        unfold happy_window_end.
        assert (Hi_range: i < Zlength l) by (rewrite H0; lia).
        assert (Hi1_range: i - 1 < Zlength l) by (rewrite H0; lia).
        assert (Hi2_range: i - 2 < Zlength l) by (rewrite H0; lia).
        apply Znth_app_l_0 with (d := 0) in Hi_range as Hiapp;
          [| apply Hi_range].
        apply Znth_app_l_0 with (d := 0) in Hi1_range as Hi1app;
          [| apply Hi1_range].
        apply Znth_app_l_0 with (d := 0) in Hi2_range as Hi2app;
          [| apply Hi2_range].
        rewrite Hiapp in H.
        rewrite Hi1app in H.
        rewrite Hi2app in H0.
        split; [| split].
        -- assumption.
        -- assumption.
        -- destruct (Z.eq_dec i 2).
           ++ subst i.
              unfold happy_adjacent in H2.
              simpl in H2.
              assumption.
           ++ assert (Hi_gt_2: 2 < i) by lia.
              assert (Hprev: 2 <= i - 1 < i) by lia.
              apply H1 in Hprev.
              unfold happy_window_end in Hprev.
              destruct Hprev as [_ [_ Hprev]].
              assumption.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.
