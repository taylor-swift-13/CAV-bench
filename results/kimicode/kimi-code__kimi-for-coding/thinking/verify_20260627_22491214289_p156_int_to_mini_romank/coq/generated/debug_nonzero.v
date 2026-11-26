Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Local Open Scope Z_scope.

Lemma test : forall one ten five k d,
  0 < one -> 0 < ten -> 0 < five ->
  k = 0 ->
  Znth k (one :: ten :: nil) d <> 0.
Proof.
  intros. subst. simpl. Show. lia.
Qed.
