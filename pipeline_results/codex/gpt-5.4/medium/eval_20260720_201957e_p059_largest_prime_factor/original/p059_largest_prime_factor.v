From Coq Require Import ZArith List.

Open Scope Z_scope.

Definition divides (d n : Z) : Prop :=
  exists k : Z, n = d * k.

Definition prime (p : Z) : Prop :=
  1 < p /\
  forall d : Z, 1 < d < p -> ~ divides d p.

Definition PrimeFactor (n p : Z) : Prop :=
  prime p /\ divides p n.

Definition LargestPrimeFactor (n p : Z) : Prop :=
  PrimeFactor n p /\
  forall q : Z, PrimeFactor n q -> q <= p.
