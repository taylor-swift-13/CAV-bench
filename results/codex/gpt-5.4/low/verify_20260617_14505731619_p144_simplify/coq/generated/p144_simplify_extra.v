Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.

Local Open Scope Z_scope.

Definition ascii_range (l : list Z) : Prop :=
  forall k, 0 <= k < Zlength l -> 0 <= Znth k l 0 <= 127.
