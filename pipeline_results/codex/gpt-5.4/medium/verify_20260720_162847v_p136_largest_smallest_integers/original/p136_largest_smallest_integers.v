Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.

Local Open Scope Z_scope.

Definition zlength {A : Type} (xs : list A) : Z :=
  Z.of_nat (length xs).

Definition znth (k : Z) (xs : list Z) : Z :=
  nth (Z.to_nat k) xs 0.

Definition LargestNegativeOrZero (xs : list Z) (a : Z) : Prop :=
  (a = 0 /\
   forall k,
     0 <= k /\ k < zlength xs ->
     0 <= znth k xs) \/
  (a < 0 /\
   exists i,
     0 <= i /\ i < zlength xs /\
     znth i xs = a /\
     forall k,
       0 <= k /\ k < zlength xs ->
       znth k xs < 0 ->
       znth k xs <= a).

Definition SmallestPositiveOrZero (xs : list Z) (b : Z) : Prop :=
  (b = 0 /\
   forall k,
     0 <= k /\ k < zlength xs ->
     znth k xs <= 0) \/
  (0 < b /\
   exists i,
     0 <= i /\ i < zlength xs /\
     znth i xs = b /\
     forall k,
       0 <= k /\ k < zlength xs ->
       0 < znth k xs ->
       b <= znth k xs).
