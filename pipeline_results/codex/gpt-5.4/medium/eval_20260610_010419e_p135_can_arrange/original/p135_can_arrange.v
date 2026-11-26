Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
From AUXLib Require Import ListLib.

Import ListNotations.
Open Scope Z_scope.

Definition can_arrange_hit (l : list Z) (i : Z) : Prop :=
  0 <= i < Zlength l /\ Znth i l 0 <= i.

Definition can_arrange_prefix (i : Z) (l : list Z) (max : Z) : Prop :=
  0 <= i <= Zlength l /\
  -1 <= max < i /\
  (max = -1 \/ can_arrange_hit l max) /\
  (forall j, 0 <= j < i -> can_arrange_hit l j -> j <= max).

Definition problem_135_pre (l : list Z) : Prop :=
  NoDup l.

Definition problem_135_spec (l : list Z) (r : Z) : Prop :=
  ((r = -1 /\ forall k, ~ can_arrange_hit l k) \/
   (exists k,
      r = k /\
      can_arrange_hit l k /\
      (forall j, can_arrange_hit l j -> j <= k))).
