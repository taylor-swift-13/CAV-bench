Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Import ListNotations.
Open Scope Z_scope.

Definition has_at_most_two_digits (x : Z) : bool :=
  Z.leb (-99) x && Z.leb x 99.

Definition filtered_prefix_sum (arr : list Z) (k : Z) : Z :=
  fold_left Z.add (filter has_at_most_two_digits (sublist 0 k arr)) 0.

Definition list_int_range (arr : list Z) : Prop :=
  forall i, 0 <= i < Zlength arr -> INT_MIN <= Znth i arr 0 <= INT_MAX.

Definition filtered_prefix_sum_bounded (arr : list Z) (k : Z) : Prop :=
  forall i, 0 <= i <= k -> INT_MIN <= filtered_prefix_sum arr i <= INT_MAX.

Definition problem_122_pre (arr : list Z) (k : Z) : Prop :=
  arr <> [] /\ 1 <= k <= Zlength arr.

Definition problem_122_spec (arr : list Z) (k result : Z) : Prop :=
  result = filtered_prefix_sum arr k.
