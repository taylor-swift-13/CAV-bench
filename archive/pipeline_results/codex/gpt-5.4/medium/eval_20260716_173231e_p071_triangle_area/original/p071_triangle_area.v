Require Import Reals.

Open Scope R_scope.

Definition triangle_valid (a b c : R) : Prop :=
  a + b > c /\ a + c > b /\ b + c > a.

Definition triangle_semiperimeter (a b c : R) : R :=
  (a + b + c) / 2.

Definition triangle_heron_radicand (a b c : R) : R :=
  let h := triangle_semiperimeter a b c in
  h * (h - a) * (h - b) * (h - c).

Definition he_pow_spec (x y ret : R) : Prop :=
  (y = / 2 /\ 0 <= x /\ ret * ret = x /\ 0 <= ret) \/
  y <> / 2.

Definition triangle_area_spec (a b c ret : R) : Prop :=
  (triangle_valid a b c /\
   ret * ret = triangle_heron_radicand a b c /\
   0 <= ret) \/
  (~ triangle_valid a b c /\ ret = -1).
