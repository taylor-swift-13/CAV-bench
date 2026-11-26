Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_2321031162_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold angle_level_upto. simpl. lia.
    + dump_pre_spatial. unfold angle_nonnegative_prefix. intros k Hk. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply CharArray.full_length.
  Intros_p Hlen_nat.
  assert (Hlen : Zlength l = len).
  { rewrite length_app in Hlen_nat. simpl in Hlen_nat. rewrite Zlength_correct. lia. }
  assert (Happ_i : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | lia]. }
  assert (Hnot60_l : Znth i l 0 <> 60).
  { intro Hi60. apply H1. rewrite Happ_i. exact Hi60. }
  assert (Hnot62_l : Znth i l 0 <> 62).
  { intro Hi62. apply H0. rewrite Happ_i. exact Hi62. }
  assert (Hstep : angle_level_upto (i + 1) l = level).
  {
    unfold angle_level_upto.
    assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
    rewrite Hnat. simpl.
    match goal with
    | H : angle_level_upto i l = level |- _ => rewrite <- H
    end.
    assert (Hz : Z.of_nat (Z.to_nat i) = i) by lia.
    rewrite Hz.
    unfold angle_delta.
    rewrite <- Z.eqb_neq in Hnot60_l.
    rewrite Hnot60_l.
    rewrite <- Z.eqb_neq in Hnot62_l.
    rewrite Hnot62_l.
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split; try lia; try assumption.
    + exact Hstep.
    + unfold angle_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z_lt_eq_dec k i) as [Hlt | Heq].
      * match goal with
        | Hpref : angle_nonnegative_prefix i l |- _ => apply Hpref; lia
        end.
      * subst k. rewrite Hstep.
        match goal with
        | Hge : level >= 0 |- _ => lia
        end.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply CharArray.full_length.
  Intros_p Hlen_nat.
  assert (Hlen : Zlength l = len).
  { rewrite length_app in Hlen_nat. simpl in Hlen_nat. rewrite Zlength_correct. lia. }
  assert (Happ_i : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | lia]. }
  assert (Heq62_l : Znth i l 0 = 62).
  { rewrite <- Happ_i. exact H0. }
  assert (Hnot60_l : Znth i l 0 <> 60).
  { intro Hi60. apply H1. rewrite Happ_i. exact Hi60. }
  assert (Hstep : angle_level_upto (i + 1) l = level - 1).
  {
    unfold angle_level_upto.
    assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
    rewrite Hnat. simpl.
    match goal with
    | H : angle_level_upto i l = level |- _ => rewrite <- H
    end.
    assert (Hz : Z.of_nat (Z.to_nat i) = i) by lia.
    rewrite Hz.
    unfold angle_delta.
    rewrite <- Z.eqb_neq in Hnot60_l.
    rewrite Hnot60_l.
    rewrite <- Z.eqb_eq in Heq62_l.
    rewrite Heq62_l.
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split; try lia; try assumption.
    + exact Hstep.
    + unfold angle_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z_lt_eq_dec k i) as [Hlt | Heq].
      * match goal with
        | Hpref : angle_nonnegative_prefix i l |- _ => apply Hpref; lia
        end.
      * subst k. rewrite Hstep.
        match goal with
        | Hge : level - 1 >= 0 |- _ => lia
        end.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply CharArray.full_length.
  Intros_p Hlen_nat.
  assert (Hlen : Zlength l = len).
  { rewrite length_app in Hlen_nat. simpl in Hlen_nat. rewrite Zlength_correct. lia. }
  assert (Happ_i : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | lia]. }
  assert (Heq60_l : Znth i l 0 = 60).
  { rewrite <- Happ_i. exact H0. }
  assert (Hstep : angle_level_upto (i + 1) l = level + 1).
  {
    unfold angle_level_upto.
    assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
    rewrite Hnat. simpl.
    match goal with
    | H : angle_level_upto i l = level |- _ => rewrite <- H
    end.
    assert (Hz : Z.of_nat (Z.to_nat i) = i) by lia.
    rewrite Hz.
    unfold angle_delta.
    rewrite <- Z.eqb_eq in Heq60_l.
    rewrite Heq60_l.
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - repeat split; try lia; try assumption.
    + exact Hstep.
    + unfold angle_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z_lt_eq_dec k i) as [Hlt | Heq].
      * match goal with
        | Hpref : angle_nonnegative_prefix i l |- _ => apply Hpref; lia
        end.
      * subst k. rewrite Hstep.
        match goal with
        | Hge : level + 1 >= 0 |- _ => lia
        end.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_length.
  Intros_p Hlen_nat.
  assert (Hlen : Zlength l = len).
  { rewrite length_app in Hlen_nat. simpl in Hlen_nat. rewrite Zlength_correct. lia. }
  assert (Hi : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split.
    + match goal with
      | H : forall k : Z, _ |- forall k : Z, _ => exact H
      end.
    + unfold problem_56_spec, bool_of, angle_balanced.
      rewrite Z.eqb_refl.
      simpl.
      split.
      * intro _.
        split.
        -- match goal with
           | H : angle_level_upto len l = 0 |- _ => exact H
           end.
        -- match goal with
           | H : angle_nonnegative_prefix len l |- _ => exact H
           end.
      * intro _. reflexivity.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_length.
  Intros_p Hlen_nat.
  assert (Hlen : Zlength l = len).
  { rewrite length_app in Hlen_nat. simpl in Hlen_nat. rewrite Zlength_correct. lia. }
  assert (Hi : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split.
    + match goal with
      | H : forall k : Z, _ |- forall k : Z, _ => exact H
      end.
    + unfold problem_56_spec, bool_of, angle_balanced.
      simpl.
      split.
      * contradiction.
      * intros [Hbal_level _].
        match goal with
        | Hneq : level <> 0, Heq : angle_level_upto len l = level |- _ =>
            rewrite Heq in Hbal_level; lia
        end.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  prop_apply CharArray.full_length.
  Intros_p Hlen_nat.
  assert (Hlen : Zlength l = len).
  { rewrite length_app in Hlen_nat. simpl in Hlen_nat. rewrite Zlength_correct. lia. }
  assert (Happ_i : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | lia]. }
  assert (Heq62_l : Znth i l 0 = 62).
  { rewrite <- Happ_i. exact H0. }
  assert (Hnot60_l : Znth i l 0 <> 60).
  { intro Hi60. apply H1. rewrite Happ_i. exact Hi60. }
  assert (Hstep : angle_level_upto (i + 1) l = level - 1).
  {
    unfold angle_level_upto.
    assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
    rewrite Hnat. simpl.
    match goal with
    | H : angle_level_upto i l = level |- _ => rewrite <- H
    end.
    assert (Hz : Z.of_nat (Z.to_nat i) = i) by lia.
    rewrite Hz.
    unfold angle_delta.
    rewrite <- Z.eqb_neq in Hnot60_l.
    rewrite Hnot60_l.
    rewrite <- Z.eqb_eq in Heq62_l.
    rewrite Heq62_l.
    lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split.
    + match goal with
      | H : forall k : Z, _ |- forall k : Z, _ => exact H
      end.
    + unfold problem_56_spec, bool_of, angle_balanced.
      simpl.
      split.
      * contradiction.
      * intros [_ Hprefix].
        assert (0 <= angle_level_upto (i + 1) l).
        { apply Hprefix. rewrite Hlen. lia. }
        rewrite Hstep in H. lia.
Qed.
