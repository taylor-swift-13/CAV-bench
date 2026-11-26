Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Definition problem_41_spec_z (input output : Z) : Prop :=
  0 <= input /\
  output = input * input.
