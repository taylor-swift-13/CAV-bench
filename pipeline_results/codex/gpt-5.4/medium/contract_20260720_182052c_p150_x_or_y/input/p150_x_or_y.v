Require Import Coq.ZArith.ZArith.

Open Scope Z_scope.

Definition IsPrime (n : Z) : Prop :=
  2 <= n /\
  forall d : Z, 2 <= d < n -> n mod d <> 0.

Definition NotPrime (n : Z) : Prop :=
  ~ IsPrime n.
