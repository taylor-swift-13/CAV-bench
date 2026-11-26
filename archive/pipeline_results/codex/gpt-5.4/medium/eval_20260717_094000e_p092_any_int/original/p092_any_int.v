Require Import ZArith Uint63 Floats.PrimFloat.

Open Scope Z_scope.
Open Scope float_scope.

Notation fp32 := float.
Notation fp64 := float.

Definition fp_of_Z (z : Z) : float :=
  if (z <? 0)%Z then - (of_uint63 (of_Z (- z))) else of_uint63 (of_Z z).

Definition fp32_is_integer (x : fp32) : Prop :=
  exists z : Z, (x =? fp_of_Z z)%float = true.

Definition p092_any_int_spec (a b c : fp32) : Prop :=
  fp32_is_integer a /\
  fp32_is_integer b /\
  fp32_is_integer c /\
  (((a + b) =? c)%float = true \/
   ((a + c) =? b)%float = true \/
   ((b + c) =? a)%float = true).

Definition float_distance (x y : float) : float :=
  abs (x - y).

Definition rounded_closest_tie_away (x : fp64) (r z : Z) : Prop :=
  let dr := float_distance x (fp_of_Z r) in
  let dz := float_distance x (fp_of_Z z) in
  (dr <? dz)%float = true \/
  ((dr =? dz)%float = true /\ Z.abs r >= Z.abs z).

Definition he_round_spec (x : fp64) (r : Z) : Prop :=
  is_finite x = true /\
  forall z : Z, rounded_closest_tie_away x r z.
