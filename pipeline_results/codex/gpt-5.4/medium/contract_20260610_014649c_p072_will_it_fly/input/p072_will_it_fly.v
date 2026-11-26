Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import IntLib.
Import ListNotations.

Local Open Scope Z_scope.

Definition balanced_72 (l : list Z) : Prop :=
  l = rev l.

Definition prefix_sum_72 (l : list Z) (i : Z) : Z :=
  fold_left Z.add (sublist 0 i l) 0.

Definition will_it_fly_prefix_safe (l : list Z) : Prop :=
  forall k,
    0 <= k < Zlength l ->
    INT_MIN <= prefix_sum_72 l (k + 1) <= INT_MAX.

Definition problem_72_spec (l : list Z) (w : Z) (result : bool) : Prop :=
  (result = true /\
   balanced_72 l /\
   prefix_sum_72 l (Zlength l) <= w) \/
  (result = false /\
   (~ balanced_72 l \/ w < prefix_sum_72 l (Zlength l))).
