Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List. Import ListNotations.
Require Import Lia.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
Require Export string_bridge.
Require Import p144_simplify.

Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope string_scope.

Lemma parse_digits_z_aux_app :
  forall l1 l2 acc,
    parse_digits_z_aux (l1 ++ l2) acc = parse_digits_z_aux l2 (parse_digits_z_aux l1 acc).
Proof.
  induction l1; intros l2 acc.
  - reflexivity.
  - simpl. rewrite IHl1. reflexivity.
Qed.

Lemma parse_digits_nil :
  parse_digits nil = 0.
Proof. reflexivity. Qed.

Lemma parse_digits_cons_digit :
  forall l c,
    parse_digits (l ++ c :: nil) = parse_digits l * 10 + (c - 48).
Proof.
  intros l c.
  unfold parse_digits.
  rewrite parse_digits_z_aux_app.
  simpl. reflexivity.
Qed.

Lemma parse_digits_sublist_step :
  forall l i,
    0 <= i < Zlength l ->
    48 <= Znth i l 0 <= 57 ->
    parse_digits (sublist 0 (i + 1) l) = parse_digits (sublist 0 i l) * 10 + (Znth i l 0 - 48).
Proof.
  intros l i Hi Hdigit.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (@sublist_single Z 0 i l) by lia.
  rewrite parse_digits_cons_digit; auto.
Qed.

Lemma Znth_app_null :
  forall l i,
    0 <= i < Zlength l ->
    Znth i (app l (0 :: nil)) 0 = Znth i l 0.
Proof.
  intros. rewrite (@app_Znth1 Z 0 l (0 :: nil) i) by auto. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Helper lemmas about fraction parsing, adapted for the CAV proof.        *)
(* ------------------------------------------------------------------------ *)

Lemma parse_digits_empty : forall l i,
  parse_digits (sublist i i l) = 0.
Proof.
  intros. rewrite Zsublist_nil by lia. reflexivity.
Qed.

Lemma Znth_app_left : forall (l1 l2 : list Z) i d,
  0 <= i < Zlength l1 ->
  Znth i (l1 ++ l2) d = Znth i l1 d.
Proof.
  intros l1 l2 i d Hi.
  unfold Znth.
  rewrite app_nth1.
  - reflexivity.
  - rewrite Zlength_correct in Hi.
    assert ((Z.to_nat i < Datatypes.length l1)%nat).
    { apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia. }
    lia.
Qed.

Lemma parse_digits_step_sublist : forall l lo i,
  0 <= lo <= i ->
  i < Zlength l ->
  parse_digits (sublist lo (i + 1) l) =
    parse_digits (sublist lo i l) * 10 + digit_value (Znth i l 0).
Proof.
  intros l lo i Hlo Hi.
  rewrite (sublist_split lo (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  unfold digit_value.
  rewrite parse_digits_cons_digit.
  reflexivity.
Qed.

Lemma fraction_parts_num_digit : forall s slash num den i,
  fraction_parts s slash num den ->
  0 <= i < slash ->
  digit_char (Znth i s 0).
Proof.
  intros s slash num den i Hparts Hi.
  unfold fraction_parts in Hparts.
  destruct Hparts as (_ & _ & Hdigits & _).
  apply Hdigits; lia.
Qed.

Lemma fraction_parts_slash_char : forall s slash num den,
  fraction_parts s slash num den ->
  Znth slash s 0 = 47.
Proof.
  intros s slash num den Hparts.
  unfold fraction_parts in Hparts.
  tauto.
Qed.

Lemma fraction_parts_den_digit : forall s slash num den i,
  fraction_parts s slash num den ->
  slash < i < Zlength s ->
  digit_char (Znth i s 0).
Proof.
  intros s slash num den i Hparts Hi.
  unfold fraction_parts in Hparts.
  destruct Hparts as (_ & _ & _ & Hdigits & _).
  apply Hdigits; lia.
Qed.

Lemma fraction_parts_num_value : forall s slash num den,
  fraction_parts s slash num den ->
  num = parse_digits (sublist 0 slash s).
Proof.
  intros s slash num den Hparts.
  unfold fraction_parts in Hparts.
  tauto.
Qed.

Lemma fraction_parts_den_value : forall s slash num den,
  fraction_parts s slash num den ->
  den = parse_digits (sublist (slash + 1) (Zlength s) s).
Proof.
  intros s slash num den Hparts.
  unfold fraction_parts in Hparts.
  tauto.
Qed.

Lemma fraction_parts_prefix_num_bound : forall s slash num den i,
  fraction_parts s slash num den ->
  0 <= i <= slash ->
  0 <= parse_digits (sublist 0 i s) <= num.
Proof.
  intros s slash num den i Hparts Hi.
  unfold fraction_parts in Hparts.
  destruct Hparts as (_ & _ & _ & _ & _ & _ & Hprefix & _).
  apply Hprefix; lia.
Qed.

Lemma fraction_parts_prefix_den_bound : forall s slash num den i,
  fraction_parts s slash num den ->
  slash + 1 <= i <= Zlength s ->
  0 <= parse_digits (sublist (slash + 1) i s) <= den.
Proof.
  intros s slash num den i Hparts Hi.
  unfold fraction_parts in Hparts.
  destruct Hparts as (_ & _ & _ & _ & _ & _ & _ & Hprefix & _).
  apply Hprefix; lia.
Qed.

Lemma fraction_parts_slash_char_app : forall s slash num den,
  fraction_parts s slash num den ->
  Znth slash (s ++ [0]) 0 = 47.
Proof.
  intros s slash num den Hparts.
  rewrite Znth_app_left by (unfold fraction_parts in Hparts; lia).
  apply fraction_parts_slash_char with (num := num) (den := den).
  exact Hparts.
Qed.

Lemma fraction_parts_num_loop_lt : forall s slash num den i,
  fraction_parts s slash num den ->
  0 <= i <= slash ->
  Znth i (s ++ [0]) 0 <> 47 ->
  i < slash.
Proof.
  intros s slash num den i Hparts Hi Hneq.
  destruct (Z_lt_ge_dec i slash) as [Hlt | Hge]; [exact Hlt |].
  assert (i = slash) by lia.
  subst.
  exfalso.
  apply Hneq.
  apply fraction_parts_slash_char_app with (num := num) (den := den).
  exact Hparts.
Qed.

Lemma fraction_parts_num_digit_app : forall s slash num den i,
  fraction_parts s slash num den ->
  0 <= i < slash ->
  digit_char (Znth i (s ++ [0]) 0).
Proof.
  intros s slash num den i Hparts Hi.
  rewrite Znth_app_left by (unfold fraction_parts in Hparts; lia).
  exact (fraction_parts_num_digit s slash num den i Hparts Hi).
Qed.

Lemma fraction_parts_den_digit_app : forall s slash num den i,
  fraction_parts s slash num den ->
  slash < i < Zlength s ->
  digit_char (Znth i (s ++ [0]) 0).
Proof.
  intros s slash num den i Hparts Hi.
  rewrite Znth_app_left by (unfold fraction_parts in Hparts; lia).
  exact (fraction_parts_den_digit s slash num den i Hparts Hi).
Qed.

Lemma fraction_parts_num_step_bound : forall s slash num den i,
  fraction_parts s slash num den ->
  0 <= i < slash ->
  0 <= parse_digits (sublist 0 (i + 1) s) <= num.
Proof.
  intros s slash num den i Hparts Hi.
  exact (fraction_parts_prefix_num_bound s slash num den (i + 1) Hparts ltac:(lia)).
Qed.

Lemma fraction_parts_den_step_bound : forall s slash num den i,
  fraction_parts s slash num den ->
  slash + 1 <= i < Zlength s ->
  0 <= parse_digits (sublist (slash + 1) (i + 1) s) <= den.
Proof.
  intros s slash num den i Hparts Hi.
  exact (fraction_parts_prefix_den_bound s slash num den (i + 1) Hparts ltac:(lia)).
Qed.

Lemma fraction_parts_den_done : forall s slash num den i d,
  fraction_parts s slash num den ->
  i >= Zlength s ->
  i <= Zlength s ->
  d = parse_digits (sublist (slash + 1) i s) ->
  d = den.
Proof.
  intros s slash num den i d Hparts Hge Hle Hd.
  assert (i = Zlength s) by lia.
  subst i.
  rewrite Hd.
  symmetry.
  apply fraction_parts_den_value with (slash := slash) (num := num).
  exact Hparts.
Qed.

Lemma fraction_parts_num_step_value : forall s slash num den i,
  fraction_parts s slash num den ->
  0 <= i < slash ->
  parse_digits (sublist 0 (i + 1) s) =
    parse_digits (sublist 0 i s) * 10 + (Znth i (s ++ [0]) 0 - 48).
Proof.
  intros s slash num den i Hparts Hi.
  rewrite Znth_app_left by (unfold fraction_parts in Hparts; lia).
  unfold digit_value.
  rewrite parse_digits_step_sublist by (unfold fraction_parts in Hparts; lia).
  reflexivity.
Qed.

Lemma fraction_parts_den_step_value : forall s slash num den i,
  fraction_parts s slash num den ->
  slash + 1 <= i < Zlength s ->
  parse_digits (sublist (slash + 1) (i + 1) s) =
    parse_digits (sublist (slash + 1) i s) * 10 + (Znth i (s ++ [0]) 0 - 48).
Proof.
  intros s slash num den i Hparts Hi.
  rewrite Znth_app_left by (unfold fraction_parts in Hparts; lia).
  unfold digit_value.
  rewrite parse_digits_step_sublist by (unfold fraction_parts in Hparts; lia).
  reflexivity.
Qed.

Lemma fraction_parts_slash_index : forall s slash num den i,
  fraction_parts s slash num den ->
  0 <= i <= slash ->
  Znth i (s ++ [0]) 0 = 47 ->
  i = slash.
Proof.
  intros s slash num den i Hparts Hi Hchar.
  destruct (Z_lt_ge_dec i slash) as [Hlt | Hge]; [| lia].
  rewrite Znth_app_left in Hchar by (unfold fraction_parts in Hparts; lia).
  pose proof (fraction_parts_num_digit s slash num den i Hparts ltac:(lia)) as Hdigit.
  unfold digit_char in Hdigit.
  lia.
Qed.

Lemma problem_144_spec_intro : forall x n sx sn a b c d output,
  fraction_parts x sx a b ->
  fraction_parts n sn c d ->
  fraction_values_safe a b c d ->
  output = (if Z.eqb (Z.rem (a * c) (b * d)) 0 then 1 else 0) ->
  problem_144_spec x n output.
Proof.
  intros x n sx sn a b c d output Hx Hn _ Hout.
  subst output.
  unfold problem_144_spec.
  exists sx, sn, a, b, c, d.
  split; [exact Hx |].
  split; [exact Hn |].
  unfold bool_of.
  destruct (Z.eqb (Z.rem (a * c) (b * d)) 0); reflexivity.
Qed.
