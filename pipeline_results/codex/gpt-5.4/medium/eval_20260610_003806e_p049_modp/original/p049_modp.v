Require Import Coq.ZArith.ZArith.

Open Scope Z_scope.

Definition modp_spec (n p r : Z) : Prop :=
  r = Z.modulo (2 ^ n) p.
