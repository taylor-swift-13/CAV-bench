Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import p016_count_distinct_characters.

Import ListNotations.
Local Open Scope Z_scope.

Lemma mem_zb_true_iff :
  forall x l, mem_zb x l = true <-> In x l.
Proof.
  intros x l; induction l as [| y ys IH]; simpl.
  - split; intros H; [discriminate | contradiction].
  - destruct (Z.eqb_spec x y).
    + subst. split; intros _; [left; reflexivity | reflexivity].
    + rewrite IH. split.
      * intros H. right; exact H.
      * intros [H | H]; [congruence | exact H].
Qed.

Lemma mem_zb_false_iff :
  forall x l, mem_zb x l = false <-> ~ In x l.
Proof.
  intros x l.
  destruct (mem_zb x l) eqn:Hmem.
  - rewrite mem_zb_true_iff in Hmem.
    split; [discriminate | intros Hnot; contradiction].
  - split.
    + intros _ Hin. rewrite <- mem_zb_true_iff in Hin. congruence.
    + intros _. reflexivity.
Qed.

Lemma collect_lower_app :
  forall seen xs ys,
    collect_lower seen (xs ++ ys) = collect_lower (collect_lower seen xs) ys.
Proof.
  intros seen xs; revert seen.
  induction xs as [| x xs IH]; intros seen ys; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma collect_lower_mem_preserve :
  forall x seen input,
    mem_zb x seen = true ->
    mem_zb x (collect_lower seen input) = true.
Proof.
  intros x seen input Hmem.
  rewrite mem_zb_true_iff in Hmem |- *.
  revert seen Hmem.
  induction input as [| a rest IH]; intros seen Hmem; simpl.
  - exact Hmem.
  - apply IH.
    unfold add_unique.
    destruct (mem_zb (lower a) seen) eqn:Ha; simpl.
    + exact Hmem.
    + destruct (Z.eqb_spec x (lower a)); [subst; left; reflexivity | right; exact Hmem].
Qed.

Lemma collect_lower_mem_true_of_input :
  forall x seen input y,
    In y input ->
    x = lower y ->
    mem_zb x (collect_lower seen input) = true.
Proof.
  intros x seen input; revert seen.
  induction input as [| a rest IH]; intros seen y Hin Hx; simpl in Hin.
  - contradiction.
  - destruct Hin as [Hin | Hin].
    + subst y. subst x. simpl.
      unfold add_unique.
      destruct (mem_zb (lower a) seen) eqn:Hmem.
      * apply collect_lower_mem_preserve. exact Hmem.
      * apply collect_lower_mem_preserve.
        apply mem_zb_true_iff. left. reflexivity.
    + apply IH with (y := y); assumption.
Qed.

Lemma collect_lower_mem_false :
  forall x seen input,
    mem_zb x seen = false ->
    (forall y, In y input -> lower y <> x) ->
    mem_zb x (collect_lower seen input) = false.
Proof.
  intros x seen input; revert seen.
  induction input as [| a rest IH]; intros seen Hseen Hnot; simpl.
  - exact Hseen.
  - apply IH.
    + unfold add_unique.
      specialize (Hnot a (or_introl eq_refl)).
      destruct (mem_zb (lower a) seen) eqn:Hmem.
      * exact Hseen.
      * simpl. destruct (Z.eqb_spec x (lower a)); [congruence | exact Hseen].
    + intros y Hy. apply Hnot. right; exact Hy.
Qed.

Lemma in_sublist0_lower_not :
  forall l i c,
    0 <= i <= Zlength l ->
    (forall k, 0 <= k < i -> lower (Znth k l 0) <> c) ->
    forall y, In y (sublist 0 i l) -> lower y <> c.
Proof.
  intros l i c Hi Hnot y Hy.
  destruct (In_nth _ _ 0 Hy) as [n [Hn Hy_nth]].
  assert (Hrange : 0 <= Z.of_nat n < i).
  {
    pose proof (Zlength_sublist0 i l ltac:(lia)) as Hsub_len.
    rewrite Zlength_correct in Hsub_len.
    lia.
  }
  specialize (Hnot (Z.of_nat n) Hrange).
  rewrite <- Hy_nth.
  replace (nth n (sublist 0 i l) 0) with
    (Znth (Z.of_nat n) (sublist 0 i l) 0)
    by (unfold Znth; rewrite Nat2Z.id; reflexivity).
  rewrite Znth_sublist0 by lia.
  exact Hnot.
Qed.

Lemma count_distinct_lower_upto_succ_new :
  forall i l,
    0 <= i < Zlength l ->
    (forall k, 0 <= k < i -> lower (Znth k l 0) <> lower (Znth i l 0)) ->
    count_distinct_lower_upto (i + 1) l =
      count_distinct_lower_upto i l + 1.
Proof.
  intros i l Hi Hnot.
  unfold count_distinct_lower_upto, distinct_lower_prefix.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite collect_lower_app. simpl.
  unfold add_unique.
  rewrite collect_lower_mem_false.
  - simpl. lia.
  - reflexivity.
  - apply in_sublist0_lower_not; lia || exact Hnot.
Qed.

Lemma count_distinct_lower_upto_succ_seen :
  forall i l,
    0 <= i < Zlength l ->
    (exists k, 0 <= k < i /\ lower (Znth k l 0) = lower (Znth i l 0)) ->
    count_distinct_lower_upto (i + 1) l =
      count_distinct_lower_upto i l.
Proof.
  intros i l Hi [k [Hk Hk_eq]].
  unfold count_distinct_lower_upto, distinct_lower_prefix.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite collect_lower_app. simpl.
  unfold add_unique.
  assert (Hin : In (Znth k l 0) (sublist 0 i l)).
  {
    rewrite <- (Znth_sublist0 0 k i l) by lia.
    unfold Znth.
    apply nth_In.
    pose proof (Zlength_sublist0 i l ltac:(lia)) as Hsub_len.
    rewrite Zlength_correct in Hsub_len.
    lia.
  }
  rewrite (collect_lower_mem_true_of_input (lower (Znth i l 0)) [] (sublist 0 i l)
             (Znth k l 0)); [reflexivity | exact Hin | symmetry; exact Hk_eq].
Qed.

Lemma count_distinct_lower_upto_full_spec :
  forall l len count,
    0 <= len ->
    Zlength l = len ->
    count = count_distinct_lower_upto len l ->
    problem_16_spec l count.
Proof.
  intros l len count Hlen HZ Hcount.
  subst count.
  unfold problem_16_spec, count_distinct_lower_upto, distinct_lower_prefix.
  rewrite sublist_self by (symmetry; exact HZ).
  rewrite Zlength_correct. reflexivity.
Qed.
