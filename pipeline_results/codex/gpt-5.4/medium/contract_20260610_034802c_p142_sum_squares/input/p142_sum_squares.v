Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Import ListNotations.
Open Scope Z_scope.

Definition transformed_value (idx x : Z) : Z :=
  if Z.eqb (Z.modulo idx 3) 0 then x * x
  else if Z.eqb (Z.modulo idx 4) 0 then x * x * x
  else x.

Fixpoint transformed_sum_from (start : Z) (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => transformed_value start x + transformed_sum_from (start + 1) xs
  end.

Definition transformed_prefix_sum (l : list Z) (k : Z) : Z :=
  transformed_sum_from 0 (sublist 0 k l).

Definition list_int_range (l : list Z) : Prop :=
  forall i, 0 <= i < Zlength l -> INT_MIN <= Znth i l 0 <= INT_MAX.

Definition transformed_entries_safe (l : list Z) : Prop :=
  forall i,
    0 <= i < Zlength l ->
    let x := Znth i l 0 in
    if Z.eqb (Z.modulo i 3) 0 then
      INT_MIN <= x * x <= INT_MAX
    else if Z.eqb (Z.modulo i 4) 0 then
      INT_MIN <= x * x <= INT_MAX /\ INT_MIN <= x * x * x <= INT_MAX
    else
      True.

Definition transformed_prefix_sum_bounded (l : list Z) (n : Z) : Prop :=
  forall i, 0 <= i <= n -> INT_MIN <= transformed_prefix_sum l i <= INT_MAX.

Definition problem_142_spec (l : list Z) (result : Z) : Prop :=
  result = transformed_sum_from 0 l.
