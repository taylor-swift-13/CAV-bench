From Coq Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.

Inductive binary_digits_for : Z -> list Z -> Prop :=
| binary_digits_for_one :
    binary_digits_for 1 [49]
| binary_digits_for_even :
    forall q s,
      1 <= q ->
      binary_digits_for q s ->
      binary_digits_for (2 * q) (app s [48])
| binary_digits_for_odd :
    forall q s,
      1 <= q ->
      binary_digits_for q s ->
      binary_digits_for (2 * q + 1) (app s [49]).

Definition rounded_avg_value (n m : Z) : Z :=
  (n + m) / 2.

Definition rounded_avg_result (n m : Z) (out : list Z) : Prop :=
  if Z_gt_dec n m
  then out = [45; 49]
  else binary_digits_for (rounded_avg_value n m) out.
