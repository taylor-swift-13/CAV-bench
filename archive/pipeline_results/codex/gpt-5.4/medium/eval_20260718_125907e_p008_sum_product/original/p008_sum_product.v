Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition int_min : Z := -2147483648.
Definition int_max : Z := 2147483647.

Fixpoint list_product (l : list Z) : Z :=
  match l with
  | [] => 1
  | x :: xs => x * list_product xs
  end.

Fixpoint partial_sums_in_int_range_from (acc : Z) (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs =>
      int_min <= acc + x <= int_max /\
      partial_sums_in_int_range_from (acc + x) xs
  end.

Definition partial_sums_in_int_range (l : list Z) : Prop :=
  partial_sums_in_int_range_from 0 l.

Fixpoint partial_products_in_int_range_from (acc : Z) (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs =>
      int_min <= acc * x <= int_max /\
      partial_products_in_int_range_from (acc * x) xs
  end.

Definition partial_products_in_int_range (l : list Z) : Prop :=
  partial_products_in_int_range_from 1 l.
