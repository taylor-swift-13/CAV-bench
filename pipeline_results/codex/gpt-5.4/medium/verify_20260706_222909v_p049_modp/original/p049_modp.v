Require Import ZArith.

Open Scope Z_scope.

Definition pow2_mod (n p : Z) : Z := Z.modulo (Z.pow 2 n) p.
