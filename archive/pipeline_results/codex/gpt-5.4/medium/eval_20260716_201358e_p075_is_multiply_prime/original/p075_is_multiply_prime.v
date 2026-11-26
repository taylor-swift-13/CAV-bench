Require Import Coq.ZArith.ZArith.
Require Export Coq.ZArith.Znumtheory.

Local Open Scope Z_scope.

Definition multiply_prime3 (a : Z) : Prop :=
  exists p q r,
    2 <= p /\
    2 <= q /\
    2 <= r /\
    prime p /\
    prime q /\
    prime r /\
    a = p * q * r.
