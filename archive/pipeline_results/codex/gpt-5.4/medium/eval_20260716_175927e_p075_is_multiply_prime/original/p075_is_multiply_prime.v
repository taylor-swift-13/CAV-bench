Require Import ZArith.

Open Scope Z_scope.

Definition is_prime (n : Z) : Prop :=
  2 <= n /\
  forall d : Z, 2 <= d < n -> n mod d <> 0.

Definition is_multiply_prime (a : Z) : Prop :=
  exists p q r : Z,
    is_prime p /\
    is_prime q /\
    is_prime r /\
    a = p * q * r.

Definition multiply_prime_result (a ret : Z) : Prop :=
  (ret = 1 /\ is_multiply_prime a) \/
  (ret = 0 /\ ~ is_multiply_prime a).
