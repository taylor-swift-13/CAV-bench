Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import p114_minSubArraySum.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma min_suffix_prefix_1 :
  forall nums,
    1 <= Zlength nums ->
    min_suffix_prefix 1 nums = Znth 0 nums 0.
Proof.
  intros nums Hlen.
  unfold min_suffix_prefix.
  simpl.
  reflexivity.
Qed.

Lemma min_subarray_prefix_1 :
  forall nums,
    1 <= Zlength nums ->
    min_subarray_prefix 1 nums = Znth 0 nums 0.
Proof.
  intros nums Hlen.
  unfold min_subarray_prefix.
  simpl.
  reflexivity.
Qed.

Lemma min_suffix_prefix_step_neg :
  forall nums i,
    1 <= i < Zlength nums ->
    min_suffix_prefix i nums < 0 ->
    min_suffix_prefix (i + 1) nums =
      min_suffix_prefix i nums + Znth i nums 0.
Proof.
Admitted.

Lemma min_suffix_prefix_step_nonneg :
  forall nums i,
    1 <= i < Zlength nums ->
    0 <= min_suffix_prefix i nums ->
    min_suffix_prefix (i + 1) nums = Znth i nums 0.
Proof.
Admitted.

Lemma min_subarray_prefix_step_lt :
  forall nums i,
    1 <= i < Zlength nums ->
    min_suffix_prefix (i + 1) nums < min_subarray_prefix i nums ->
    min_subarray_prefix (i + 1) nums = min_suffix_prefix (i + 1) nums.
Proof.
Admitted.

Lemma min_subarray_prefix_step_ge :
  forall nums i,
    1 <= i < Zlength nums ->
    min_subarray_prefix i nums <= min_suffix_prefix (i + 1) nums ->
    min_subarray_prefix (i + 1) nums = min_subarray_prefix i nums.
Proof.
Admitted.

Lemma problem_114_spec_from_min_subarray_prefix :
  forall nums,
    problem_114_pre nums ->
    problem_114_spec nums (min_subarray_prefix (Zlength nums) nums).
Proof.
Admitted.
