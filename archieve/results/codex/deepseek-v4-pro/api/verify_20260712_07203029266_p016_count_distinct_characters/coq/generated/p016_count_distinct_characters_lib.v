Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
Require Import Coq.micromega.Lia.
Require Import Coq.Arith.PeanoNat.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p016_count_distinct_characters.

Import ListNotations.
Local Open Scope Z_scope.

(* Helper: lower when character is uppercase (65-90) *)
Lemma lower_upper : forall c,
  65 <= c <= 90 ->
  lower c = c + 32.
Proof.
  intros c Hc.
  unfold lower, is_upper_zb.
  destruct Hc as [Hle Hge].
  apply Z.leb_le in Hle.
  apply Z.leb_le in Hge.
  rewrite Hle, Hge.
  reflexivity.
Qed.

(* Helper: lower when character is not uppercase (c < 65) *)
Lemma lower_not_upper_lt : forall c,
  c < 65 ->
  lower c = c.
Proof.
  intros c Hc.
  unfold lower, is_upper_zb.
  apply Z.leb_gt in Hc.
  rewrite Hc.
  reflexivity.
Qed.

(* Helper: lower when character is not uppercase (c > 90) *)
Lemma lower_not_upper_gt : forall c,
  c > 90 ->
  lower c = c.
Proof.
  intros c Hc.
  unfold lower, is_upper_zb.
  apply Z.leb_gt in Hc.
  rewrite Hc.
  destruct (Z.leb 65 c); reflexivity.
Qed.

(* Helper: lower_seen_state initial state *)
Lemma lower_seen_state_init : forall i l c,
  c = lower (Znth i l 0) ->
  lower_seen_state 0 i l c 0.
Proof.
  intros i l c Hc.
  unfold lower_seen_state.
  split; [left; reflexivity |].
  split; [exact Hc |].
  split.
  - intros H; exfalso; lia.
  - intros k Hk; exfalso; lia.
Qed.

(* Helper: lower_seen_state step when match found *)
Lemma lower_seen_state_step_match : forall j i l c seen,
  lower_seen_state j i l c seen ->
  lower (Znth j l 0) = c ->
  lower_seen_state (j + 1) i l c 1.
Proof.
  intros j i l c seen [Hseen [Hc [Hseen1 Hseen0]]] Hmatch.
  unfold lower_seen_state.
  split; [right; reflexivity |].
  split; [exact Hc |].
  split.
  - intros _. exists j. split; [lia | exact Hmatch].
  - intros H. exfalso; lia.
Qed.

(* Helper: lower_seen_state step when no match *)
Lemma lower_seen_state_step_nomatch : forall j i l c seen,
  lower_seen_state j i l c seen ->
  lower (Znth j l 0) <> c ->
  lower_seen_state (j + 1) i l c seen.
Proof.
  intros j i l c seen [Hseen [Hc [Hseen1 Hseen0]]] Hnomatch.
  unfold lower_seen_state.
  split; [exact Hseen |].
  split; [exact Hc |].
  split.
  - intros Hseen_eq1.
    destruct Hseen as [Hseen0' | Hseen1'].
    + exfalso; lia.
    + apply Hseen1 in Hseen1'.
      destruct Hseen1' as [k [Hk Hk_eq]].
      exists k. split; [lia | exact Hk_eq].
  - intros Hseen_eq0.
    destruct Hseen as [Hseen0' | Hseen1'].
    + intros k Hk.
      assert (k < j \/ k = j) as [Hkj | Hkj] by lia.
      * apply Hseen0; lia.
      * subst k. exact Hnomatch.
    + exfalso; lia.
Qed.

(* Key lemma: count_distinct_lower_upto at full length equals Zlength of collect_lower *)
Lemma count_distinct_lower_upto_full : forall i l,
  Zlength l = i ->
  count_distinct_lower_upto i l = Zlength (collect_lower [] l).
Proof.
  intros i l Hlen.
  unfold count_distinct_lower_upto, distinct_lower_prefix.
  rewrite (sublist_same 0 i l) by lia.
  reflexivity.
Qed.

(* The return witness: after loop, count = count_distinct_lower_upto(n, l) and n = Zlength(l) *)
Lemma problem_16_spec_from_count : forall l count n,
  Zlength l = n ->
  count = count_distinct_lower_upto n l ->
  problem_16_spec l count.
Proof.
  intros l count n Hlen Hcount.
  unfold problem_16_spec.
  rewrite Hcount.
  apply count_distinct_lower_upto_full; auto.
Qed.
