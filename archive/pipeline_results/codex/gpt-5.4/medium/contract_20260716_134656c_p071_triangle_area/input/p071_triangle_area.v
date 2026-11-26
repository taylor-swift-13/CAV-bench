Require Import Reals.

Open Scope R_scope.

Definition he_pow_spec (x y ret : R) : Prop :=
  y = / 2 /\
  0 <= x /\
  0 <= ret /\
  ret * ret = x.

Definition valid_triangle_r (a b c : R) : Prop :=
  a + b > c /\ a + c > b /\ b + c > a.

Definition triangle_semiperimeter_r (a b c : R) : R :=
  (a + b + c) / 2.

Definition triangle_area_radicand_r (a b c : R) : R :=
  let s := triangle_semiperimeter_r a b c in
  s * (s - a) * (s - b) * (s - c).

Definition TriangleAreaSpec (a b c ret : R) : Prop :=
  (~ valid_triangle_r a b c /\ ret = -1) \/
  (valid_triangle_r a b c /\
   he_pow_spec (triangle_area_radicand_r a b c) (/ 2) ret).
