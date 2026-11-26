Require Import Coq.ZArith.ZArith.

Open Scope Z_scope.

Definition divides (d n : Z) : Prop :=
  exists k : Z, n = d * k.

Definition prime (p : Z) : Prop :=
  1 < p /\
  forall d : Z, divides d p -> 1 < d -> d < p -> False.

Definition LargestPrimeFactor (n p : Z) : Prop :=
  prime p /\
  divides p n /\
  forall q : Z, prime q -> divides q n -> q <= p.
