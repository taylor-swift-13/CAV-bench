Require Import ZArith.
Require Import Lia.

Open Scope Z_scope.

Definition prime (p : Z) : Prop :=
  2 <= p /\
  forall d : Z, 2 <= d < p -> p mod d <> 0.

Definition multiply_prime3 (a : Z) : Prop :=
  exists p q r : Z,
    prime p /\
    prime q /\
    prime r /\
    a = p * q * r.
