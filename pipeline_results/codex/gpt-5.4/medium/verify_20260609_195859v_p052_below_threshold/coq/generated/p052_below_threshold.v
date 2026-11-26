Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.

Local Open Scope Z_scope.
Local Open Scope list.

Definition problem_52_pre (_ : list Z) : Prop := True.

Definition below_threshold_all (l : list Z) (t : Z) : Prop :=
  Forall (fun x => x < t) l.

Definition problem_52_spec (l : list Z) (t : Z) (b : bool) : Prop :=
  if b then
    below_threshold_all l t
  else
    exists i,
      0 <= i < Zlength l /\
      Znth i l 0 >= t /\
      below_threshold_all (sublist 0 i l) t.

Lemma below_threshold_all_nil : forall t, below_threshold_all nil t.
Proof. intros; constructor. Qed.

Lemma below_threshold_all_extend :
  forall l t x,
    below_threshold_all l t ->
    x < t ->
    below_threshold_all (l ++ x :: nil) t.
Proof.
  intros l t x Hlt Hx.
  induction Hlt.
  - simpl. constructor; [lia | constructor].
  - simpl. constructor; auto.
Qed.

Lemma problem_52_spec_sublist_0 :
  forall input_l t,
    problem_52_spec (sublist 0 0 input_l) t true.
Proof.
  intros.
  unfold problem_52_spec, below_threshold_all.
  rewrite Zsublist_nil by lia.
  constructor.
Qed.

Lemma problem_52_spec_step :
  forall input_l t i,
    0 <= i ->
    i < Zlength input_l ->
    problem_52_spec (sublist 0 i input_l) t true ->
    Znth i input_l 0 < t ->
    problem_52_spec (sublist 0 (i + 1) input_l) t true.
Proof.
  intros input_l t i Hi0 HiLen Hspec HiLt.
  unfold problem_52_spec in *.
  unfold below_threshold_all in *.
  rewrite (sublist_split 0 (i + 1) i input_l) by lia.
  rewrite (sublist_single 0 i input_l) by lia.
  simpl.
  apply below_threshold_all_extend; auto.
Qed.

Lemma problem_52_spec_full_true :
  forall input_l t i,
    i = Zlength input_l ->
    problem_52_spec (sublist 0 i input_l) t true ->
    problem_52_spec input_l t true.
Proof.
  intros input_l t i Hi Hspec.
  unfold problem_52_spec in *.
  subst i.
  rewrite sublist_self in Hspec by reflexivity.
  exact Hspec.
Qed.

Lemma problem_52_spec_false_intro :
  forall input_l t i,
    0 <= i < Zlength input_l ->
    Znth i input_l 0 >= t ->
    problem_52_spec (sublist 0 i input_l) t true ->
    problem_52_spec input_l t false.
Proof.
  intros input_l t i HiRange HiGe Hprefix.
  unfold problem_52_spec in *.
  destruct HiRange as [Hi0 HiLen].
  exists i.
  repeat split; auto.
Qed.
