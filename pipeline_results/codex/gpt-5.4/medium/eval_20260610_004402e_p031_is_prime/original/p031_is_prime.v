Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.

Local Open Scope Z_scope.

Definition problem_31_pre (n : Z) : Prop :=
  n <= 3037000499.

Definition divides (d n : Z) : Prop :=
  exists k : Z, n = d * k.

Definition prime_Z (n : Z) : Prop :=
  1 < n /\
  forall d : Z, 1 < d < n -> ~ divides d n.

Definition problem_31_spec (n : Z) (b : bool) : Prop :=
  (prime_Z n <-> b = true).
