Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint sum_product_sum (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => x + sum_product_sum xs
  end.

Fixpoint sum_product_product (l : list Z) : Z :=
  match l with
  | [] => 1
  | x :: xs => x * sum_product_product xs
  end.
