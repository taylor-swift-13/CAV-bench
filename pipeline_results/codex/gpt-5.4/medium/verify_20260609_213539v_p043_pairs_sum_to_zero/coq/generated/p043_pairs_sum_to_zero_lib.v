Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
From AUXLib Require Import ListLib.

Open Scope Z_scope.

Definition no_zero_sum_outer (input : list Z) (i n : Z) : Prop :=
  forall x y,
    0 <= x < i ->
    x < y < n ->
    Znth x input 0 + Znth y input 0 <> 0.

Definition no_zero_sum_inner (input : list Z) (i j n : Z) : Prop :=
  no_zero_sum_outer input i n /\
  forall y,
    i < y < j ->
    Znth i input 0 + Znth y input 0 <> 0.
