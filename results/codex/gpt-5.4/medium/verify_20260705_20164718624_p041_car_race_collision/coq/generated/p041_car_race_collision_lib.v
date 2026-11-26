Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Definition problem_41_spec_z (n output : Z) : Prop :=
  0 <= n /\ output = n * n.
