Require Import Coq.Lists.List Coq.ZArith.ZArith Coq.Bool.Bool.
Import ListNotations.
Open Scope Z_scope.

Require Import Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Fixpoint first_digit_aux (fuel : nat) (x : Z) : Z :=
  match fuel with
  | O => x
  | S fuel' =>
      if x <? 10 then x else first_digit_aux fuel' (x / 10)
  end.

Definition first_digit (x : Z) : Z :=
  first_digit_aux (Z.to_nat x) x.

Definition odd_digit (x : Z) : bool :=
  Z.eqb (Z.rem x 2) 1.

Definition special_number (x : Z) : bool :=
  if Z.ltb 10 x
  then andb (odd_digit (first_digit x)) (odd_digit (Z.rem x 10))
  else false.

Fixpoint count_special_filter_upto_nat (n : nat) (l : list Z) : Z :=
  match n with
  | O => 0
  | S n' =>
      let s := count_special_filter_upto_nat n' l in
      let x := Znth (Z.of_nat n') l 0 in
      if special_number x then s + 1 else s
  end.

Definition count_special_filter_upto (i : Z) (l : list Z) : Z :=
  count_special_filter_upto_nat (Z.to_nat i) l.

Definition special_filter_int_range (lst : list Z) : Prop :=
  forall i,
    0 <= i ->
    i <= Zlength lst ->
    0 <= count_special_filter_upto i lst <= i.

Definition problem_146_spec (lst : list Z) (output : Z) : Prop :=
  output = count_special_filter_upto (Zlength lst) lst.
