Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Import ListNotations.
Local Open Scope Z_scope.

Lemma angle_level_upto_0 : forall l, angle_level_upto 0 l = 0.
Proof.
  intros. unfold angle_level_upto, angle_level_upto_nat. simpl. reflexivity.
Qed.

Lemma angle_level_upto_S :
  forall i l, 0 <= i ->
    angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta (Znth i l 0).
Proof.
  intros. unfold angle_level_upto in *.
  rewrite Z2Nat.inj_add by lia.
  rewrite Nat.add_1_r.
  simpl.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma angle_nonnegative_prefix_S :
  forall i l, 0 <= i ->
    angle_nonnegative_prefix (i + 1) l <->
    angle_nonnegative_prefix i l /\ 0 <= angle_level_upto (i + 1) l.
Proof.
  intros. unfold angle_nonnegative_prefix.
  split.
  - intros Hp. split.
    + intros k Hk. apply Hp. lia.
    + apply Hp. lia.
  - intros [Hp Hle] k Hk.
    assert (k < i \/ k = i) as H0 by lia.
    destruct H0.
    + apply Hp. lia.
    + subst. apply Hle.
Qed.

Lemma Znth_app_l :
  forall {A : Type} (l1 l2 : list A) i d,
    0 <= i < Zlength l1 -> Znth i (l1 ++ l2) d = Znth i l1 d.
Proof.
  intros. unfold Znth.
  rewrite app_nth1.
  - reflexivity.
  - rewrite Zlength_correct in H.
    assert (Z.to_nat i < Z.to_nat (Z.of_nat (length l1)))%nat by (apply Z2Nat.inj_lt; lia).
    rewrite Nat2Z.id in H0. exact H0.
Qed.

Lemma angle_delta_60 : angle_delta 60 = 1.
Proof.
  unfold angle_delta. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma angle_delta_62 : angle_delta 62 = -1.
Proof.
  unfold angle_delta.
  destruct (62 =? 60) eqn:E.
  - apply Z.eqb_eq in E. lia.
  - destruct (62 =? 62) eqn:E2.
    + reflexivity.
    + apply Z.eqb_neq in E2. lia.
Qed.

Lemma angle_delta_other : forall c, c <> 60 -> c <> 62 -> angle_delta c = 0.
Proof.
  intros. unfold angle_delta.
  destruct (c =? 60) eqn:E1.
  - apply Z.eqb_eq in E1. contradiction.
  - destruct (c =? 62) eqn:E2.
    + apply Z.eqb_eq in E2. contradiction.
    + reflexivity.
Qed.

Lemma Znth_In :
  forall {A : Type} i (l : list A) d, 0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros. unfold Znth.
  rewrite Zlength_correct in H.
  assert (Z.to_nat i < Z.to_nat (Z.of_nat (length l)))%nat by (apply Z2Nat.inj_lt; lia).
  rewrite Nat2Z.id in H0.
  apply nth_In. auto.
Qed.

Lemma Forall_problem_56_char :
  forall l i, problem_56_pre l -> 0 <= i < Zlength l ->
    Znth i l 0 = 60 \/ Znth i l 0 = 62.
Proof.
  intros. unfold problem_56_pre in H.
  apply Forall_forall with (x := Znth i l 0) in H.
  - auto.
  - apply Znth_In; lia.
Qed.
