Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import p142_sum_squares.

Import ListNotations.
Open Scope Z_scope.

Lemma transformed_sum_from_app_single :
  forall l start x,
    transformed_sum_from start (l ++ [x]) =
    transformed_sum_from start l + transformed_value (start + Zlength l) x.
Proof.
  induction l as [| a l IH]; intros start x.
  - simpl.
    change (Zlength (@nil Z)) with 0.
    replace (start + 0) with start by lia.
    rewrite Z.add_0_r.
    reflexivity.
  - simpl.
    rewrite IH.
    rewrite Zlength_cons.
    replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
    rewrite Z.add_assoc.
    reflexivity.
Qed.

Lemma transformed_prefix_sum_step :
  forall l i,
    0 <= i < Zlength l ->
    transformed_prefix_sum l (i + 1) =
    transformed_prefix_sum l i + transformed_value i (Znth i l 0).
Proof.
  intros l i Hi.
  unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite transformed_sum_from_app_single.
  rewrite Zlength_sublist0 by lia.
  simpl. lia.
Qed.

Lemma transformed_prefix_sum_at_length :
  forall l,
    transformed_prefix_sum l (Zlength l) = transformed_sum_from 0 l.
Proof.
  intros l.
  unfold transformed_prefix_sum.
  rewrite sublist_self by reflexivity.
  reflexivity.
Qed.
