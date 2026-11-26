Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Require Import p144_simplify.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition ascii_range (l : list Z) : Prop :=
  forall k, 0 <= k < Zlength l -> 0 <= Znth k l 0 <= 127.

Lemma parse_digits_z_aux_app_single :
  forall l acc x,
    parse_digits_z_aux (l ++ x :: nil) acc =
    parse_digits_z_aux (x :: nil) (parse_digits_z_aux l acc).
Proof.
  induction l as [| h t IH]; intros acc x; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma parse_digits_app_single :
  forall l x,
    parse_digits (l ++ x :: nil) = parse_digits l * 10 + digit_value x.
Proof.
  intros l x.
  unfold parse_digits.
  rewrite parse_digits_z_aux_app_single.
  simpl.
  reflexivity.
Qed.
