Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Definition PrimeLike (p : Z) : Prop :=
  2 <= p /\ forall d, 2 <= d < p -> p mod d <> 0.

Definition NoFactorBefore (x hi : Z) : Prop :=
  forall d, 2 <= d < hi -> d < x -> x mod d <> 0.

Definition PrimeFactorBound (orig cur hi : Z) : Prop :=
  forall p,
    2 <= p <= orig ->
    orig mod p = 0 ->
    PrimeLike p ->
    p < hi ->
    p <= cur.

Definition FactorizedByBelow (orig cur hi : Z) : Prop :=
  exists k,
    1 <= k /\
    orig = cur * k /\
    forall p,
      2 <= p <= k ->
      k mod p = 0 ->
      PrimeLike p ->
      p < hi.

Definition QuotientKeepsCurrentFactor (orig cur i : Z) : Prop :=
  exists k,
    1 <= k /\
    orig = cur * k /\
    (k mod i = 0 -> i <= cur).
