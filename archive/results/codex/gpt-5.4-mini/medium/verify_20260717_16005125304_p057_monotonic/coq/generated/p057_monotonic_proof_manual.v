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
From SimpleC.EE.CAV.verify_20260717_16005125304_p057_monotonic Require Import p057_monotonic_goal.
From SimpleC.EE.CAV.verify_20260717_16005125304_p057_monotonic Require Import p057_monotonic_proof_auto.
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
  intros l_size_pre input PreH1 PreH2 PreH3 PreH4.
  unfold problem_57_prefix_z, nondecreasing_57, nonincreasing_57.
  split.
  - left. split; [lia |].
    intros j Hj.
    lia.
  - left. split; [lia |].
    intros j Hj.
    lia.
Qed.

Lemma proof_of_monotonic_entail_wit_1 : monotonic_entail_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_entail_wit_1_split_goal_1 l_size_pre input PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_monotonic_entail_wit_2_1_split_goal_1 : monotonic_entail_wit_2_1_split_goal_1.
Proof.
  intros input incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  unfold problem_57_prefix_z, nondecreasing_57, nonincreasing_57 in *.
  destruct PreH6 as [Hinc Hdec].
  destruct Hinc as [[Hinc1 Hnd] | [Hinc0 Hndnot]].
  - split.
    + left. split; [exact Hinc1 |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hlt | ->].
      * apply Hnd; lia.
      * lia.
    + right. split; [reflexivity |].
      intro Hni.
      pose proof (Hni i ltac:(lia)) as Hbad.
      lia.
  - split.
    + right. split; [exact Hinc0 |].
      intro Hnew.
      apply Hndnot.
      intros j Hj.
      apply Hnew; lia.
    + right. split; [reflexivity |].
      intro Hni.
      pose proof (Hni i ltac:(lia)) as Hbad.
      lia.
Qed.

Lemma proof_of_monotonic_entail_wit_2_1 : monotonic_entail_wit_2_1.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_entail_wit_2_1_split_goal_1 input incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_monotonic_entail_wit_2_2_split_goal_1 : monotonic_entail_wit_2_2_split_goal_1.
Proof.
  intros input incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  unfold problem_57_prefix_z, nondecreasing_57, nonincreasing_57 in *.
  destruct PreH6 as [Hinc Hdec].
  destruct Hdec as [[Hdec1 Hni] | [Hdec0 Hninot]].
  - split.
    + right. split; [reflexivity |].
      intro Hnd.
      pose proof (Hnd i ltac:(lia)) as Hbad.
      lia.
    + left. split; [exact Hdec1 |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hlt | ->].
      * apply Hni; lia.
      * lia.
  - split.
    + right. split; [reflexivity |].
      intro Hnd.
      pose proof (Hnd i ltac:(lia)) as Hbad.
      lia.
    + right. split; [exact Hdec0 |].
      intro Hnew.
      apply Hninot.
      intros j Hj.
      apply Hnew; lia.
Qed.

Lemma proof_of_monotonic_entail_wit_2_2 : monotonic_entail_wit_2_2.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_entail_wit_2_2_split_goal_1 input incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_monotonic_entail_wit_2_3_split_goal_1 : monotonic_entail_wit_2_3_split_goal_1.
Proof.
  intros input incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  unfold problem_57_prefix_z, nondecreasing_57, nonincreasing_57 in *.
  destruct PreH6 as [Hinc Hdec].
  destruct Hinc as [[Hinc1 Hnd] | [Hinc0 Hndnot]];
  destruct Hdec as [[Hdec1 Hni] | [Hdec0 Hninot]].
  - split.
    + left. split; [exact Hinc1 |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hlt | ->].
      * apply Hnd; lia.
      * lia.
    + left. split; [exact Hdec1 |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hlt | ->].
      * apply Hni; lia.
      * lia.
  - split.
    + left. split; [exact Hinc1 |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hlt | ->].
      * apply Hnd; lia.
      * lia.
    + right. split; [exact Hdec0 |].
      intro Hnew.
      apply Hninot.
      intros j Hj.
      apply Hnew; lia.
  - split.
    + right. split; [exact Hinc0 |].
      intro Hnew.
      apply Hndnot.
      intros j Hj.
      apply Hnew; lia.
    + left. split; [exact Hdec1 |].
      intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H as [Hlt | ->].
      * apply Hni; lia.
      * lia.
  - split.
    + right. split; [exact Hinc0 |].
      intro Hnew.
      apply Hndnot.
      intros j Hj.
      apply Hnew; lia.
    + right. split; [exact Hdec0 |].
      intro Hnew.
      apply Hninot.
      intros j Hj.
      apply Hnew; lia.
Qed.

Lemma proof_of_monotonic_entail_wit_2_3 : monotonic_entail_wit_2_3.
Proof.
  right.
  pre_process.
  entailer!.
  exact (proof_of_monotonic_entail_wit_2_3_split_goal_1 input incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_monotonic_return_wit_1_split_goal_1 : monotonic_return_wit_1_split_goal_1.
Proof.
  intros input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  assert (Hi : i = Zlength input) by lia.
  unfold problem_57_spec_z, nondecreasing_57, nonincreasing_57 in *.
  right.
  split; [reflexivity |].
  intro Hspec.
  destruct Hspec as [Hnd | Hni].
  - destruct PreH6 as [Hinc Hdec].
    destruct Hinc as [[Hinc1 Hnd0] | [Hinc0 Hndnot]].
    + apply PreH2 in Hinc1.
      contradiction.
    + apply Hndnot.
      intros j Hj.
      rewrite Hi in Hnd.
      apply Hnd.
      lia.
  - destruct PreH6 as [Hinc Hdec].
    destruct Hdec as [[Hdec1 Hni0] | [Hdec0 Hninot]].
    + apply PreH1 in Hdec1.
      contradiction.
    + apply Hninot.
      intros j Hj.
      rewrite Hi in Hni.
      apply Hni.
      lia.
Qed.

Lemma proof_of_monotonic_return_wit_1_split_goal_spatial : monotonic_return_wit_1_split_goal_spatial.
Proof.
  intros l_size_pre l_pre input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_monotonic_return_wit_1 : monotonic_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - exact (proof_of_monotonic_return_wit_1_split_goal_1 input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
  - exact (proof_of_monotonic_return_wit_1_split_goal_spatial l_size_pre l_pre input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_monotonic_return_wit_2_split_goal_1 : monotonic_return_wit_2_split_goal_1.
Proof.
  intros input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  assert (Hi : i = Zlength input) by lia.
  unfold problem_57_spec_z, nondecreasing_57, nonincreasing_57 in *.
  left.
  split; [reflexivity |].
  left.
  destruct PreH5 as [Hinc Hdec].
  destruct Hinc as [[Hinc1 Hnd] | [Hinc0 Hndnot]].
  - rewrite Hi in Hnd.
    exact Hnd.
  - exfalso.
    apply Hinc0.
    reflexivity.
Qed.

Lemma proof_of_monotonic_return_wit_2_split_goal_spatial : monotonic_return_wit_2_split_goal_spatial.
Proof.
  intros l_size_pre l_pre input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_monotonic_return_wit_2 : monotonic_return_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - exact (proof_of_monotonic_return_wit_2_split_goal_1 input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5).
  - exact (proof_of_monotonic_return_wit_2_split_goal_spatial l_size_pre l_pre input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5).
Qed.

Lemma proof_of_monotonic_return_wit_3_split_goal_1 : monotonic_return_wit_3_split_goal_1.
Proof.
  intros input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  assert (Hi : i = Zlength input) by lia.
  unfold problem_57_spec_z, nondecreasing_57, nonincreasing_57 in *.
  left.
  split; [reflexivity |].
  left.
  destruct PreH6 as [Hinc Hdec].
  destruct Hdec as [[Hdec1 Hni] | [Hdec0 Hninot]].
  - rewrite Hi in Hni.
    exact Hni.
  - exfalso.
    apply Hdec0.
    reflexivity.
Qed.

Lemma proof_of_monotonic_return_wit_3_split_goal_spatial : monotonic_return_wit_3_split_goal_spatial.
Proof.
  intros l_size_pre l_pre input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_monotonic_return_wit_3 : monotonic_return_wit_3.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - exact (proof_of_monotonic_return_wit_3_split_goal_1 input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
  - exact (proof_of_monotonic_return_wit_3_split_goal_spatial l_size_pre l_pre input l incr decr l_size i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.
