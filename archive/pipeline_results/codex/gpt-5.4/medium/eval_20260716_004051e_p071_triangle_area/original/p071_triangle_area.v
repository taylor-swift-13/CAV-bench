Require Import Reals.

Open Scope R_scope.

Definition he_pow_spec (x y r : R) : Prop :=
  (y = 0%R /\ r = 1%R) \/
  (y = / 2 /\ 0%R <= r /\ r * r = x).

Definition triangle_valid (a b c : R) : Prop :=
  c < a + b /\ b < a + c /\ a < b + c.

Definition triangle_semiperimeter (a b c : R) : R :=
  (a + b + c) / 2.

Definition triangle_area_result (a b c area : R) : Prop :=
  let h := triangle_semiperimeter a b c in
  he_pow_spec (h * (h - a) * (h - b) * (h - c)) (/ 2) area.

Definition triangle_result (a b c area : R) : Prop :=
  (~ triangle_valid a b c /\ area = -1) \/
  (triangle_valid a b c /\ triangle_area_result a b c area).
