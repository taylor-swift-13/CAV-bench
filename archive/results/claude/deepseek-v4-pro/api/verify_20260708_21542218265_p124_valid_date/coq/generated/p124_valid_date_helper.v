Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
Require Import SetsClass.SetsClass. Import SetsNotation.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p124_valid_date.
Local Open Scope Z_scope.

Lemma Znth0_app_cons : forall l x,
  Znth 0 (app l (cons x nil)) 0 = Znth 0 l 0.
Proof.
  intros. unfold Znth. rewrite Z2Nat.inj_0.
  destruct l; simpl; auto.
Qed.

Lemma Znth1_app_cons : forall l x,
  Znth 1 (app l (cons x nil)) 0 = Znth 1 l 0.
Proof.
  intros. unfold Znth. rewrite Z2Nat.inj_add; try lia.
  simpl. destruct l; simpl; auto.
  destruct l; simpl; auto.
Qed.

Lemma Znth3_app_cons : forall l x,
  Znth 3 (app l (cons x nil)) 0 = Znth 3 l 0.
Proof.
  intros. unfold Znth. rewrite Z2Nat.inj_add; try lia.
  simpl. destruct l; simpl; auto.
  destruct l; simpl; auto.
  destruct l; simpl; auto.
  destruct l; simpl; auto.
Qed.

Lemma Znth4_app_cons : forall l x,
  Znth 4 (app l (cons x nil)) 0 = Znth 4 l 0.
Proof.
  intros. unfold Znth. rewrite Z2Nat.inj_add; try lia.
  simpl. destruct l; simpl; auto.
  destruct l; simpl; auto.
  destruct l; simpl; auto.
  destruct l; simpl; auto.
  destruct l; simpl; auto.
Qed.

Lemma date_prefix_valid_char : forall i l k,
  0 <= k < i -> date_prefix_valid i l -> date_char_valid k l.
Proof.
  unfold date_prefix_valid. intros. apply H0. lia.
Qed.

Lemma date_char_valid_digit : forall k l,
  k <> 2 -> k <> 5 -> date_char_valid k l -> is_digit (Znth k l 0).
Proof.
  unfold date_char_valid, is_digit.
  intros. destruct (orb (Z.eqb k 2) (Z.eqb k 5)) eqn:Heq.
  - apply orb_true_iff in Heq. destruct Heq.
    + apply Z.eqb_eq in H2. congruence.
    + apply Z.eqb_eq in H2. congruence.
  - auto.
Qed.

Lemma is_digit_range : forall x, is_digit x -> 48 <= x <= 57.
Proof.
  unfold is_digit. intros. lia.
Qed.

Lemma date_prefix_valid_digit0 : forall i l,
  i >= 10 -> date_prefix_valid i l -> is_digit (Znth 0 l 0).
Proof.
  intros. apply date_char_valid_digit with (k := 0); try lia.
  apply date_prefix_valid_char with (k := 0); lia.
Qed.

Lemma date_prefix_valid_digit1 : forall i l,
  i >= 10 -> date_prefix_valid i l -> is_digit (Znth 1 l 0).
Proof.
  intros. apply date_char_valid_digit with (k := 1); try lia.
  apply date_prefix_valid_char with (k := 1); lia.
Qed.

Lemma date_prefix_valid_digit3 : forall i l,
  i >= 10 -> date_prefix_valid i l -> is_digit (Znth 3 l 0).
Proof.
  intros. apply date_char_valid_digit with (k := 3); try lia.
  apply date_prefix_valid_char with (k := 3); lia.
Qed.

Lemma date_prefix_valid_digit4 : forall i l,
  i >= 10 -> date_prefix_valid i l -> is_digit (Znth 4 l 0).
Proof.
  intros. apply date_char_valid_digit with (k := 4); try lia.
  apply date_prefix_valid_char with (k := 4); lia.
Qed.

Lemma date_prefix_valid_sep2 : forall i l,
  i >= 10 -> date_prefix_valid i l -> Znth 2 l 0 = 45.
Proof.
  intros. pose proof (date_prefix_valid_char i l 2 ltac:(lia) H0).
  unfold date_char_valid in H1.
  destruct (orb (Z.eqb 2 2) (Z.eqb 2 5)) eqn:Heq.
  - auto.
  - apply orb_false_iff in Heq. destruct Heq. apply Z.eqb_neq in H2. lia.
Qed.

Lemma date_prefix_valid_sep5 : forall i l,
  i >= 10 -> date_prefix_valid i l -> Znth 5 l 0 = 45.
Proof.
  intros. pose proof (date_prefix_valid_char i l 5 ltac:(lia) H0).
  unfold date_char_valid in H1.
  destruct (orb (Z.eqb 5 2) (Z.eqb 5 5)) eqn:Heq.
  - apply orb_true_iff in Heq. destruct Heq.
    + apply Z.eqb_eq in H2. lia.
    + auto.
  - apply orb_false_iff in Heq. destruct Heq. apply Z.eqb_neq in H3. lia.
Qed.

Lemma month_in_bounds : forall d0 d1,
  48 <= d0 <= 57 -> 48 <= d1 <= 57 ->
  INT_MIN <= (d0 - 48) * 10 + (d1 - 48) <= INT_MAX.
Proof.
  intros. lia.
Qed.

Lemma day_in_bounds : forall d0 d1,
  48 <= d0 <= 57 -> 48 <= d1 <= 57 ->
  INT_MIN <= (d0 - 48) * 10 + (d1 - 48) <= INT_MAX.
Proof.
  intros. lia.
Qed.

Lemma sub_expr_bounds : forall x,
  48 <= x <= 57 ->
  INT_MIN <= x - 48 <= INT_MAX.
Proof.
  intros. lia.
Qed.

Lemma Zlength_app_cons : forall l x,
  Zlength (app l (cons x nil)) = Zlength l + 1.
Proof.
  intros. rewrite Zlength_app. simpl. lia.
Qed.
