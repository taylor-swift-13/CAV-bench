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
From SimpleC.EE.CAV.proof_20260715_22495932067_p057_monotonic Require Import p057_monotonic_goal.
From SimpleC.EE.CAV.proof_20260715_22495932067_p057_monotonic Require Import p057_monotonic_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p057_monotonic.
Local Open Scope sac.

Lemma proof_of_monotonic_entail_wit_1_split_goal_1 : monotonic_entail_wit_1_split_goal_1.
Proof.
  intros.
  unfold problem_57_prefix_z, nondecreasing_57, nonincreasing_57.
  split.
  - left. split; [lia | intros j Hj; lia].
  - left. split; [lia | intros j Hj; lia].
Qed.

Lemma proof_of_monotonic_entail_wit_1 : monotonic_entail_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_entail_wit_1_split_goal_1
    l_size_pre input PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_monotonic_entail_wit_2_1_split_goal_1 : monotonic_entail_wit_2_1_split_goal_1.
Proof.
  intros l_size_pre input incr decr i Hgt Hge Hlt H1 Hle Hmax Hzlen Hpre Hprefix.
  unfold problem_57_prefix_z in Hprefix |- *.
  unfold nondecreasing_57, nonincreasing_57 in *.
  destruct Hprefix as [Hincr Hdecr].
  split.
  - destruct Hincr as [[-> Hnd] | [-> Hnnd]].
    + left. split; [lia |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hjlt | ->].
      * apply Hnd; lia.
      * lia.
    + right. split; [lia |].
      intro Hcontra.
      apply Hnnd.
      intros j Hj.
      apply Hcontra.
      lia.
  - right. split; [lia |].
    intro Hni.
    specialize (Hni i).
    assert (1 <= i < i + 1) by lia.
    specialize (Hni H).
    lia.
Qed.

Lemma proof_of_monotonic_entail_wit_2_1 : monotonic_entail_wit_2_1.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_entail_wit_2_1_split_goal_1
    l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_monotonic_entail_wit_2_2_split_goal_1 : monotonic_entail_wit_2_2_split_goal_1.
Proof.
  intros l_size_pre input incr decr i Hlepair Hltpair Hlt H1 Hle Hmax Hzlen Hpre Hprefix.
  unfold problem_57_prefix_z in Hprefix |- *.
  unfold nondecreasing_57, nonincreasing_57 in *.
  destruct Hprefix as [Hincr Hdecr].
  split.
  - right. split; [lia |].
    intro Hnd.
    specialize (Hnd i).
    assert (1 <= i < i + 1) by lia.
    specialize (Hnd H).
    lia.
  - destruct Hdecr as [[-> Hni] | [-> Hnni]].
    + left. split; [lia |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hjlt | ->].
      * apply Hni; lia.
      * exact Hlepair.
    + right. split; [lia |].
      intro Hcontra.
      apply Hnni.
      intros j Hj.
      apply Hcontra.
      lia.
Qed.

Lemma proof_of_monotonic_entail_wit_2_2 : monotonic_entail_wit_2_2.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_entail_wit_2_2_split_goal_1
    l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_monotonic_entail_wit_2_3_split_goal_1 : monotonic_entail_wit_2_3_split_goal_1.
Proof.
  intros l_size_pre input incr decr i Hlepair Hgepair Hlt H1 Hle Hmax Hzlen Hpre Hprefix.
  unfold problem_57_prefix_z in Hprefix |- *.
  unfold nondecreasing_57, nonincreasing_57 in *.
  destruct Hprefix as [Hincr Hdecr].
  split.
  - destruct Hincr as [[-> Hnd] | [-> Hnnd]].
    + left. split; [lia |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hjlt | ->].
      * apply Hnd; lia.
      * lia.
    + right. split; [lia |].
      intro Hcontra.
      apply Hnnd.
      intros j Hj.
      apply Hcontra.
      lia.
  - destruct Hdecr as [[-> Hni] | [-> Hnni]].
    + left. split; [lia |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hjlt | ->].
      * apply Hni; lia.
      * exact Hlepair.
    + right. split; [lia |].
      intro Hcontra.
      apply Hnni.
      intros j Hj.
      apply Hcontra.
      lia.
Qed.

Lemma proof_of_monotonic_entail_wit_2_3 : monotonic_entail_wit_2_3.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_entail_wit_2_3_split_goal_1
    l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_monotonic_return_wit_1_split_goal_1 : monotonic_return_wit_1_split_goal_1.
Proof.
  intros l_size_pre input incr decr i Hdecr_ne1 Hincr_ne1 Hige H1 Hle Hmax Hzlen Hpre Hprefix.
  assert (i = l_size_pre) by lia.
  subst i.
  unfold problem_57_spec_z, problem_57_prefix_z in *.
  destruct Hprefix as [Hincr Hdecr].
  right.
  split; [lia |].
  intro Hmono.
  rewrite Hzlen in Hmono.
  destruct Hmono as [Hnd | Hni].
  - destruct Hincr as [[Hincr_eq1 _] | [_ Hnnd]].
    + apply Hincr_ne1. exact Hincr_eq1.
    + apply Hnnd. exact Hnd.
  - destruct Hdecr as [[Hdecr_eq1 _] | [_ Hnni]].
    + apply Hdecr_ne1. exact Hdecr_eq1.
    + apply Hnni. exact Hni.
Qed.

Lemma proof_of_monotonic_return_wit_1 : monotonic_return_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_return_wit_1_split_goal_1
    l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_monotonic_return_wit_2_split_goal_1 : monotonic_return_wit_2_split_goal_1.
Proof.
  intros l_size_pre input incr decr i Hincr1 Hige H1 Hle Hmax Hzlen Hpre Hprefix.
  assert (i = l_size_pre) by lia.
  subst i.
  unfold problem_57_spec_z, problem_57_prefix_z in *.
  rewrite Hzlen.
  destruct Hprefix as [Hincr _].
  left.
  split; [lia |].
  destruct Hincr as [[_ Hnd] | [Hincr0 _]].
  - left. exact Hnd.
  - lia.
Qed.

Lemma proof_of_monotonic_return_wit_2 : monotonic_return_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_return_wit_2_split_goal_1
    l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed.

Lemma proof_of_monotonic_return_wit_3_split_goal_1 : monotonic_return_wit_3_split_goal_1.
Proof.
  intros l_size_pre input incr decr i Hdecr1 Hinc1 Hige H1 Hle Hmax Hzlen Hpre Hprefix.
  assert (i = l_size_pre) by lia.
  subst i.
  unfold problem_57_spec_z, problem_57_prefix_z in *.
  rewrite Hzlen.
  destruct Hprefix as [_ Hdecr].
  left.
  split; [lia |].
  destruct Hdecr as [[_ Hni] | [Hdecr0 _]].
  - right. exact Hni.
  - lia.
Qed.

Lemma proof_of_monotonic_return_wit_3 : monotonic_return_wit_3.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_return_wit_3_split_goal_1
    l_size_pre input incr decr i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.
