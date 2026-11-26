Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.

Local Open Scope Z_scope.

Definition LargestPrimeFactor (n p : Z) : Prop :=
  prime p /\
  Z.divide p n /\
  (forall q : Z, prime q -> Z.divide q n -> q <= p).
