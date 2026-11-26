Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p066_digitSum.
Import ListNotations.
Local Open Scope Z_scope.

Lemma sum_upper_list_app : forall l1 l2,
  sum_upper_list (l1 ++ l2) = sum_upper_list l1 + sum_upper_list l2.
Proof.
  induction l1; intros; simpl.
  - lia.
  - rewrite IHl1. destruct (is_upper a); lia.
Qed.

Lemma sum_upper_list_single : forall x,
  sum_upper_list (x :: nil) = (if is_upper x then x else 0).
Proof.
  intros x. simpl. lia.
Qed.

Lemma sum_upper_upto_0 : forall l, sum_upper_upto 0 l = 0.
Proof.
  intros l.
  unfold sum_upper_upto.
  simpl.
  reflexivity.
Qed.

Lemma firstn_S_nth : forall (A : Type) (l : list A) (n : nat) (d : A),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ nth n l d :: nil.
Proof.
  induction l; intros; simpl in *; try lia.
  destruct n; simpl.
  - reflexivity.
  - f_equal. apply IHl; lia.
Qed.

Lemma sum_upper_upto_S : forall l i,
  0 <= i < Zlength l ->
  sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0).
Proof.
  intros l i Hi.
  unfold sum_upper_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite firstn_S_nth with (d := 0).
  - rewrite sum_upper_list_app.
    simpl.
    unfold Znth.
    rewrite Z.add_0_r.
    reflexivity.
  - rewrite Zlength_correct in Hi.
    assert (H: (Z.to_nat i < Z.to_nat (Z.of_nat (length l)))%nat).
    { apply Z2Nat.inj_lt; lia. }
    replace (Z.to_nat (Z.of_nat (length l))) with (length l) in H by lia.
    exact H.
Qed.

Lemma sum_upper_upto_S_upper : forall l i,
  0 <= i < Zlength l ->
  is_upper (Znth i l 0) = true ->
  sum_upper_upto (i + 1) l = sum_upper_upto i l + Znth i l 0.
Proof.
  intros l i Hi Hupper.
  rewrite sum_upper_upto_S by lia.
  rewrite Hupper.
  reflexivity.
Qed.

Lemma sum_upper_upto_S_not_upper : forall l i,
  0 <= i < Zlength l ->
  is_upper (Znth i l 0) = false ->
  sum_upper_upto (i + 1) l = sum_upper_upto i l.
Proof.
  intros l i Hi Hupper.
  rewrite sum_upper_upto_S by lia.
  rewrite Hupper.
  lia.
Qed.

Lemma sum_upper_upto_full : forall l,
  sum_upper_upto (Zlength l) l = sum_upper_list l.
Proof.
  intros l.
  unfold sum_upper_upto.
  rewrite Zlength_correct.
  replace (Z.to_nat (Z.of_nat (length l))) with (length l) by lia.
  rewrite firstn_all.
  reflexivity.
Qed.

Lemma is_upper_true : forall x,
  65 <= x <= 90 -> is_upper x = true.
Proof.
  intros x [H1 H2].
  unfold is_upper.
  assert (H1b: (65 <=? x) = true) by (apply Z.leb_le; lia).
  assert (H2b: (x <=? 90) = true) by (apply Z.leb_le; lia).
  rewrite H1b, H2b.
  reflexivity.
Qed.

Lemma is_upper_false_lt : forall x,
  x < 65 -> is_upper x = false.
Proof.
  intros x H.
  unfold is_upper.
  assert (H1b: (65 <=? x) = false) by (apply Z.leb_gt; lia).
  rewrite H1b.
  reflexivity.
Qed.

Lemma is_upper_false_gt : forall x,
  x > 90 -> is_upper x = false.
Proof.
  intros x H.
  unfold is_upper.
  assert (H1b: (65 <=? x) = true) by (apply Z.leb_le; lia).
  assert (H2b: (x <=? 90) = false) by (apply Z.leb_gt; lia).
  rewrite H1b, H2b.
  reflexivity.
Qed.

Lemma Znth_app_l_zero : forall l i,
  0 <= i < Zlength l ->
  Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros l i Hi.
  rewrite app_Znth1 by lia.
  reflexivity.
Qed.
