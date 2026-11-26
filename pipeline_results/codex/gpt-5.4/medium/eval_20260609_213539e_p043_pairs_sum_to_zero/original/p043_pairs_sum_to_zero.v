Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
From AUXLib Require Import ListLib.
Import ListNotations.
Open Scope Z_scope.

Definition problem_43_pre (input : list Z) : Prop := True.

Definition problem_43_spec (input : list Z) (output : bool) : Prop :=
  (exists i j : Z,
    i <> j /\
    0 <= i < Zlength input /\
    0 <= j < Zlength input /\
    Znth i input 0 + Znth j input 0 = 0) <->
  output = true.

Require Import Coq.micromega.Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.

Definition pair_sum_int_range (l : list Z) (n : Z) : Prop :=
  forall i j,
    0 <= i < j ->
    j < n ->
    INT_MIN <= Znth i l 0 + Znth j l 0 <= INT_MAX.
