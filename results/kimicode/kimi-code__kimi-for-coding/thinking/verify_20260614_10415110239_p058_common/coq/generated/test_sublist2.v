Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
From ListLib.General Require Import Length.
Require Import p058_common.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list.

Lemma sublist_0_S :
  forall (l : list Z) i,
    0 <= i < Zlength l ->
    sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil.
Proof.
  intros l i Hi.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  reflexivity.
Qed.
