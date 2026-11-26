Require Import Reals.
Require Import ZArith.

Open Scope R_scope.

Definition p002_truncate_number_spec (number ret : R) : Prop :=
  0 <= ret /\
  ret < 1 /\
  exists k : Z,
    IZR k <= number /\
    number < IZR k + 1 /\
    ret = number - IZR k.
