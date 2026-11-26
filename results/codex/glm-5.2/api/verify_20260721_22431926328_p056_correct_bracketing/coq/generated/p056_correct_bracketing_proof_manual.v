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
From SimpleC.EE.CAV.verify_20260721_22431926328_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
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
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold angle_nonnegative_prefix. intros k Hk. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { apply app_Znth1. split; [exact H5 | rewrite H9; exact H2]. }
  assert (Hne60 : Znth i l 0 <> 60). { rewrite <- Hznth. exact H1. }
  assert (Hne62 : Znth i l 0 <> 62). { rewrite <- Hznth. exact H0. }
  assert (Hdelta : angle_delta (Znth i l 0) = 0).
  { unfold angle_delta.
    destruct (Z.eqb (Znth i l 0) 60) eqn:E1; [apply Z.eqb_eq in E1; contradiction |].
    destruct (Z.eqb (Znth i l 0) 62) eqn:E2; [apply Z.eqb_eq in E2; contradiction |].
    reflexivity. }
  assert (Hsucc : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
  { unfold angle_level_upto. change (i + 1) with (Z.succ i).
    rewrite Z2Nat.inj_succ by lia. simpl. rewrite Z2Nat.id by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. rewrite Hsucc, H3, Hdelta. lia.
    + dump_pre_spatial. unfold angle_nonnegative_prefix in *.
      intros k Hk. assert (Hk' : (0 <= k < i) \/ k = i) by lia.
      destruct Hk' as [Hklt | Hkeq].
      * apply H4. lia.
      * subst k. rewrite Hsucc, <- H3, Hdelta. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { apply app_Znth1. split; [exact H5 | rewrite H9; exact H2]. }
  assert (Heq62 : Znth i l 0 = 62). { rewrite <- Hznth. exact H0. }
  assert (Hdelta : angle_delta (Znth i l 0) = -1). { rewrite Heq62. reflexivity. }
  assert (Hsucc : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
  { unfold angle_level_upto. change (i + 1) with (Z.succ i).
    rewrite Z2Nat.inj_succ by lia. simpl. rewrite Z2Nat.id by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. rewrite Hsucc, H3, Hdelta. lia.
    + dump_pre_spatial. unfold angle_nonnegative_prefix in *.
      intros k Hk. assert (Hk' : (0 <= k < i) \/ k = i) by lia.
      destruct Hk' as [Hklt | Hkeq].
      * apply H4. lia.
      * subst k. rewrite Hsucc, <- H3, Hdelta. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { apply app_Znth1. split; [exact H4 | rewrite H8; exact H1]. }
  assert (Heq60 : Znth i l 0 = 60). { rewrite <- Hznth. exact H0. }
  assert (Hdelta : angle_delta (Znth i l 0) = 1). { rewrite Heq60. reflexivity. }
  assert (Hsucc : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
  { unfold angle_level_upto. change (i + 1) with (Z.succ i).
    rewrite Z2Nat.inj_succ by lia. simpl. rewrite Z2Nat.id by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. rewrite Hsucc, H2, Hdelta. lia.
    + dump_pre_spatial. unfold angle_nonnegative_prefix in *.
      intros k Hk. assert (Hk' : (0 <= k < i) \/ k = i) by lia.
      destruct Hk' as [Hklt | Hkeq].
      * apply H3. lia.
      * subst k. rewrite Hsucc, <- H2, Hdelta. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial.
      assert (Hi : i = Zlength l) by lia.
      unfold problem_56_spec, bool_of, angle_balanced.
      split.
      * intros _. split.
        -- rewrite <- Hi. rewrite <- H1. exact H.
        -- rewrite <- Hi. exact H2.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial.
      assert (Hi : i = Zlength l) by lia.
      unfold problem_56_spec, bool_of, angle_balanced.
      split.
      * intros Hc. discriminate Hc.
      * intros [Hbal Hnp]. exfalso. apply H.
        rewrite H1, Hi. exact Hbal.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { apply app_Znth1. split; [exact H5 | rewrite H9; exact H2]. }
  assert (Heq62 : Znth i l 0 = 62). { rewrite <- Hznth. exact H0. }
  assert (Hdelta : angle_delta (Znth i l 0) = -1). { rewrite Heq62. reflexivity. }
  assert (Hsucc : angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0)).
  { unfold angle_level_upto. change (i + 1) with (Z.succ i).
    rewrite Z2Nat.inj_succ by lia. simpl. rewrite Z2Nat.id by lia. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      unfold problem_56_spec, bool_of, angle_balanced.
      split.
      * intros Hc. discriminate Hc.
      * intros [Hbal Hnp]. exfalso.
        unfold angle_nonnegative_prefix in Hnp.
        assert (Hrange : 0 <= i < Zlength l) by (split; [exact H5 | rewrite H9; exact H2]).
        specialize (Hnp i Hrange).
        rewrite Hsucc, <- H3, Hdelta in Hnp.
        lia.
Qed.
