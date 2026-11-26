Require Import Coq.Lists.List Coq.ZArith.ZArith Lia.
From AUXLib Require Import ListLib.
From ListLib Require Import Base.Positional.
Import ListNotations.
Local Open Scope Z_scope.

Require Import p114_minSubArraySum.

(** Base case lemmas *)

Lemma min_suffix_prefix_base : forall nums,
  min_suffix_prefix 1 nums = Znth 0 nums 0.
Proof.
  intros. unfold min_suffix_prefix. simpl. reflexivity.
Qed.

Lemma min_subarray_prefix_base : forall nums,
  min_subarray_prefix 1 nums = Znth 0 nums 0.
Proof.
  intros. unfold min_subarray_prefix. simpl. reflexivity.
Qed.

(** Step lemmas for min_suffix_prefix *)

Lemma min_suffix_prefix_step_pos : forall i nums,
  i >= 1 ->
  min_suffix_prefix (i+1) nums =
  if Z.ltb (min_suffix_prefix i nums) 0
  then min_suffix_prefix i nums + Znth i nums 0
  else Znth i nums 0.
Proof.
  intros i nums Hi.
  unfold min_suffix_prefix at 1 2.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  assert (Hn: Z.to_nat i >= 1)%nat by (apply Z2Nat.inj_le; lia).
  destruct (Z.to_nat i) as [|n'] eqn:Hni.
  { lia. }
  simpl.
  rewrite <- Hni.
  rewrite Nat2Z.id.
  reflexivity.
Qed.

(** Step lemmas for min_subarray_prefix *)

Lemma min_subarray_prefix_step_pos : forall i nums,
  i >= 1 ->
  min_subarray_prefix (i+1) nums =
  if Z.ltb (min_suffix_prefix (i+1) nums) (min_subarray_prefix i nums)
  then min_suffix_prefix (i+1) nums
  else min_subarray_prefix i nums.
Proof.
  intros i nums Hi.
  unfold min_subarray_prefix at 1 2.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  assert (Hn: Z.to_nat i >= 1)%nat by (apply Z2Nat.inj_le; lia).
  destruct (Z.to_nat i) as [|n'] eqn:Hni.
  { lia. }
  simpl.
  rewrite <- Hni.
  reflexivity.
Qed.

(** Correctness: min_suffix_prefix computes the minimum suffix sum of prefix i *)

Definition suffix_sum (nums : list Z) (j i : Z) : Z :=
  list_sum (sublist j (i+1) nums).

Lemma min_suffix_prefix_spec_existence : forall i nums,
  1 <= i <= Zlength nums ->
  exists j, 0 <= j < i /\ min_suffix_prefix i nums = suffix_sum nums j (i-1).
Proof.
  intros i nums Hrange.
  remember (Z.to_nat i) as n.
  assert (Hi: i = Z.of_nat n) by lia.
  clear Heqn.
  generalize dependent i.
  induction n as [|n' IH]; intros i Hi Hrange.
  { simpl in Hi. lia. }
  destruct n' as [|n''].
  {
    (* i = 1 *)
    assert (i = 1) by lia. subst i.
    exists 0. split; [lia|].
    rewrite min_suffix_prefix_base.
    unfold suffix_sum.
    assert (Zlength nums >= 1) by lia.
    rewrite (sublist_0_1_Z nums 0) by auto.
    unfold list_sum. simpl. rewrite Z.add_0_r. reflexivity.
  }
  {
    (* i >= 2 *)
    assert (Hi_ge_1: i >= 1) by lia.
    rewrite min_suffix_prefix_step_pos by lia.
    specialize (IH (i-1)).
    assert (Hi_minus_1: i-1 = Z.of_nat (S n'')) by lia.
    assert (Hrange_minus_1: 1 <= i-1 <= Zlength nums) by lia.
    specialize (IH _ Hi_minus_1 Hrange_minus_1).
    destruct IH as [j [Hj_range Heq]].
    case_eq (Z.ltb (min_suffix_prefix i nums) 0); intros Hltb.
    {
      (* min_suffix_prefix i nums < 0 *)
      rewrite Z.ltb_lt in Hltb.
      (* i-1 = j+1? Actually, we need to show that j = i-1 gives the suffix *)
      (* The minimum suffix of prefix i is the sum from j to i-1 *)
      (* After the step, the new minimum suffix is either:
         - the old minimum suffix extended by nums[i] (if old < 0)
         - just nums[i] (if old >= 0)
      *)
      (* Case 1: min_suffix_prefix(i) < 0, so min_suffix_prefix(i+1) = min_suffix_prefix(i) + Znth i nums 0 *)
      (* This should correspond to suffix starting at j and ending at i *)
      Admitted.
  }
  {
      (* Case 2: min_suffix_prefix(i) >= 0, so min_suffix_prefix(i+1) = Znth i nums 0 *)
      (* This corresponds to suffix starting at i and ending at i *)
      Admitted.
  }
Qed.

(** The main correctness lemma: min_subarray_prefix (Zlength nums) nums satisfies the spec *)
Lemma min_subarray_prefix_correct : forall nums,
  nums <> [] ->
  problem_114_spec nums (min_subarray_prefix (Zlength nums) nums).
Proof.
Admitted.