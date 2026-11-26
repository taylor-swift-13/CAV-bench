Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Local Open Scope Z_scope.

Lemma p093_Znth_app_l : forall (i: Z) (l: list Z),
  0 <= i -> i < Zlength l -> Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros. unfold Znth. rewrite app_nth1. reflexivity. lia.
Qed.
