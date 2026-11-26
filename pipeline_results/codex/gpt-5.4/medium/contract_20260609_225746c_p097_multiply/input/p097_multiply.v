Require Import Coq.ZArith.ZArith.

Open Scope Z_scope.

Definition he_abs_spec (x r : Z) : Prop :=
  r = Z.abs x.

Definition problem_97_spec (a b r : Z) : Prop :=
  r = (Z.abs a mod 10) * (Z.abs b mod 10).
