Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p061_correct_bracketing.

Import ListNotations.
Local Open Scope Z_scope.

Lemma paren_delta_le_1 : forall x, paren_delta x <= 1.
Proof.
  intros x. unfold paren_delta.
  destruct (Z.eqb x 40); destruct (Z.eqb x 41); lia.
Qed.

Lemma paren_delta_40 : paren_delta 40 = 1.
Proof. unfold paren_delta. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma paren_delta_41 : paren_delta 41 = -1.
Proof. unfold paren_delta. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma paren_delta_neq : forall x, x <> 40 -> x <> 41 -> paren_delta x = 0.
Proof.
  intros x H1 H2. unfold paren_delta.
  destruct (Z.eqb x 40) eqn:E1.
  - apply Z.eqb_eq in E1. contradiction.
  - destruct (Z.eqb x 41) eqn:E2.
    + apply Z.eqb_eq in E2. contradiction.
    + reflexivity.
Qed.

Lemma paren_level_upto_nat_upper : forall n l,
  paren_level_upto_nat n l <= Z.of_nat n.
Proof.
  induction n as [| n IH]; intros l; simpl.
  - lia.
  - pose proof (IH l). pose proof (paren_delta_le_1 (Znth (Z.of_nat n) l 0)). lia.
Qed.

Lemma paren_level_upto_upper_bound : forall i l,
  0 <= i -> paren_level_upto i l <= i.
Proof.
  intros i l Hi. unfold paren_level_upto.
  pose proof (paren_level_upto_nat_upper (Z.to_nat i) l) as Hb.
  assert (Hid : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; exact Hi).
  rewrite Hid in Hb.
  exact Hb.
Qed.

Lemma paren_level_upto_step : forall i l,
  0 <= i ->
  paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0).
Proof.
  intros i l Hi. unfold paren_level_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by
    (rewrite Z2Nat.inj_add by lia; lia).
  simpl.
  rewrite (Z2Nat.id i Hi).
  reflexivity.
Qed.

Lemma Znth_app_cons0 : forall i l,
  0 <= i < Zlength l -> Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros i l Hr. apply app_Znth1. exact Hr.
Qed.

Lemma paren_nonnegative_prefix_step : forall i l,
  paren_nonnegative_prefix i l ->
  0 <= paren_level_upto (i + 1) l ->
  paren_nonnegative_prefix (i + 1) l.
Proof.
  intros i l Hprefix Hnneg.
  unfold paren_nonnegative_prefix in *.
  intros k [Hklo Hkhi].
  destruct (Z.eq_dec k i) as [Heq | Hneq].
  - subst k. exact Hnneg.
  - apply Hprefix. split; [exact Hklo | lia].
Qed.

Lemma paren_nonnegative_prefix_fail : forall i l,
  0 <= i -> i < Zlength l -> paren_level_upto (i + 1) l < 0 ->
  ~ paren_nonnegative_prefix (Zlength l) l.
Proof.
  intros i l Hi Hilt Hneg Hprefix.
  unfold paren_nonnegative_prefix in Hprefix.
  specialize (Hprefix i (conj Hi Hilt)).
  lia.
Qed.

Lemma problem_61_spec_1 : forall l,
  problem_61_spec l 1 <-> paren_balanced l.
Proof.
  intros l. unfold problem_61_spec, bool_of. split.
  - intro H. apply H. reflexivity.
  - intro H. split.
    + intros. exact H.
    + intros. reflexivity.
Qed.

Lemma problem_61_spec_0 : forall l,
  problem_61_spec l 0 <-> ~ paren_balanced l.
Proof.
  intros l. unfold problem_61_spec, bool_of. split.
  - intro H. intro Hbal. apply H in Hbal. discriminate Hbal.
  - intro H. split.
    + intro Hbf. discriminate Hbf.
    + intro Hbal. exfalso. apply H. exact Hbal.
Qed.
