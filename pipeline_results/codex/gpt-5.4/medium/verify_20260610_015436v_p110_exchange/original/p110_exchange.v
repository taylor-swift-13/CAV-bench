Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.

Import ListNotations.
Local Open Scope Z_scope.

Definition even_zb (x : Z) : bool :=
  Z.eqb (Z.rem x 2) 0.

Fixpoint count_even_list (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => (if even_zb x then 1 else 0) + count_even_list xs
  end.

Definition problem_110_spec (lst1 lst2 : list Z) (output : Z) : Prop :=
  output =
  if Z.leb (Zlength lst1) (count_even_list lst1 + count_even_list lst2)
  then 1
  else 0.
