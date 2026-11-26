Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition zlength {A} (xs : list A) : Z :=
  Z.of_nat (length xs).

Definition znth {A} (i : Z) (xs : list A) (d : A) : A :=
  nth (Z.to_nat i) xs d.

Definition row_contains_substring (row sub : list Z) : Prop :=
  exists start,
    0 <= start /\
    start + zlength sub <= zlength row - 1 /\
    forall k,
      0 <= k /\ k < zlength sub ->
      znth (start + k) row 0 = znth k sub 0.

Inductive matching_rows_count : list (list Z) -> list Z -> Z -> Prop :=
| matching_rows_count_nil :
    forall sub,
      matching_rows_count [] sub 0
| matching_rows_count_hit :
    forall row rows sub n,
      row_contains_substring row sub ->
      matching_rows_count rows sub n ->
      matching_rows_count (row :: rows) sub (n + 1)
| matching_rows_count_miss :
    forall row rows sub n,
      ~ row_contains_substring row sub ->
      matching_rows_count rows sub n ->
      matching_rows_count (row :: rows) sub n.
