Require Import ZArith.

Open Scope Z_scope.

Definition prime (n : Z) : Prop :=
  2 <= n /\
  forall d : Z, 2 <= d < n -> n mod d <> 0.

Definition multiply_prime3 (a : Z) : Prop :=
  exists p q r : Z,
    prime p /\
    prime q /\
    prime r /\
    a = p * q * r.
