Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Require Import char_array_seg_strategy_goal.

Lemma char_array_seg_strategy31_correctness : char_array_seg_strategy31.
Proof. exact I. Qed.
Lemma char_array_seg_strategy32_correctness : char_array_seg_strategy32.
Proof. exact I. Qed.
Lemma char_array_seg_strategy33_correctness : char_array_seg_strategy33.
Proof. exact I. Qed.
Lemma char_array_seg_strategy34_correctness : char_array_seg_strategy34.
Proof. exact I. Qed.
Lemma char_array_seg_strategy35_correctness : char_array_seg_strategy35.
Proof. exact I. Qed.
Lemma char_array_seg_strategy36_correctness : char_array_seg_strategy36.
Proof. exact I. Qed.
Lemma char_array_seg_strategy37_correctness : char_array_seg_strategy37.
Proof. exact I. Qed.
Lemma char_array_seg_strategy38_correctness : char_array_seg_strategy38.
Proof. exact I. Qed.
Lemma char_array_seg_strategy39_correctness : char_array_seg_strategy39.
Proof. exact I. Qed.
Lemma char_array_seg_strategy40_correctness : char_array_seg_strategy40.
Proof. exact I. Qed.
Lemma char_array_seg_strategy41_correctness : char_array_seg_strategy41.
Proof. exact I. Qed.

Module Export char_array_seg_Strategy_Proof : char_array_seg_Strategy_Correct.
  Definition char_array_seg_strategy31_correctness := char_array_seg_strategy31_correctness.
  Definition char_array_seg_strategy32_correctness := char_array_seg_strategy32_correctness.
  Definition char_array_seg_strategy33_correctness := char_array_seg_strategy33_correctness.
  Definition char_array_seg_strategy34_correctness := char_array_seg_strategy34_correctness.
  Definition char_array_seg_strategy35_correctness := char_array_seg_strategy35_correctness.
  Definition char_array_seg_strategy36_correctness := char_array_seg_strategy36_correctness.
  Definition char_array_seg_strategy37_correctness := char_array_seg_strategy37_correctness.
  Definition char_array_seg_strategy38_correctness := char_array_seg_strategy38_correctness.
  Definition char_array_seg_strategy39_correctness := char_array_seg_strategy39_correctness.
  Definition char_array_seg_strategy40_correctness := char_array_seg_strategy40_correctness.
  Definition char_array_seg_strategy41_correctness := char_array_seg_strategy41_correctness.
End char_array_seg_Strategy_Proof.
