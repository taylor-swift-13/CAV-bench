Require Import Coq.Lists.List.
Require Import Coq.Sorting.Sorted.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition divides (d n : Z) : Prop :=
  exists k : Z, n = d * k.

Definition prime_Z (p : Z) : Prop :=
  1 < p /\
  forall d : Z, 1 < d -> d < p -> ~ divides d p.

Definition list_product (l : list Z) : Z :=
  fold_right Z.mul 1 l.

Definition nondecreasing (l : list Z) : Prop :=
  Sorted Z.le l.

Definition PrimeFactorization (n : Z) (factors : list Z) : Prop :=
  1 < n /\
  nondecreasing factors /\
  Forall prime_Z factors /\
  list_product factors = n.
