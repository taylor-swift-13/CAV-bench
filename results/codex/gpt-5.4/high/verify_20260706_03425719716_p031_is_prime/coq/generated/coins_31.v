Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Definition problem_31_spec_z (n ret : Z) : Prop :=
  ret = 1 <->
  2 <= n /\
  (forall d : Z, 2 <= d -> d * d <= n -> Z.rem n d <> 0).
