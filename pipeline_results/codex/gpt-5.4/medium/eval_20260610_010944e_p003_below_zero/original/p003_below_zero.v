Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import IntLib.
Import ListNotations.

Local Open Scope Z_scope.

Definition prefix_sum (l : list Z) (i : Z) : Z :=
  fold_left Z.add (sublist 0 i l) 0.

Definition below_zero_prefix_safe (l : list Z) : Prop :=
  forall k,
    0 <= k < Zlength l ->
    INT_MIN <= prefix_sum l (k + 1) <= INT_MAX.

Definition problem_3_spec (l : list Z) (result : bool) : Prop :=
  (result = true /\
   exists k, 0 <= k < Zlength l /\ prefix_sum l (k + 1) < 0) \/
  (result = false /\
   forall k, 0 <= k < Zlength l -> 0 <= prefix_sum l (k + 1)).
