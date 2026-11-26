From Coq Require Import List Reals ZArith.
Import ListNotations.

Open Scope R_scope.

Definition fp64 := R.

Fixpoint he_pow_nat (x : fp64) (n : nat) : fp64 :=
  match n with
  | O => 1%R
  | S n' => (x * he_pow_nat x n')%R
  end.

Definition he_half : fp64 := (1 / 2)%R.

Definition he_newton_tol : fp64 := (1 / IZR 1000000%Z)%R.

Definition he_pow_spec (x y out : fp64) : Prop :=
  (exists n : Z,
      (0 <= n)%Z /\
      y = IZR n /\
      out = he_pow_nat x (Z.to_nat n)) \/
  (y = he_half /\ 0 <= out /\ (out * out)%R = x).

Definition he_fabs_spec (x out : fp64) : Prop :=
  out = Rabs x.

Fixpoint he_poly_eval_aux (coeffs : list Z) (x : fp64) (power : nat) : fp64 :=
  match coeffs with
  | [] => 0%R
  | coeff :: tl =>
      (IZR coeff * he_pow_nat x power + he_poly_eval_aux tl x (S power))%R
  end.

Definition he_poly_eval (coeffs : list Z) (x : fp64) : fp64 :=
  he_poly_eval_aux coeffs x 0%nat.

Definition he_poly_value (coeffs : list Z) (x out : fp64) : Prop :=
  out = he_poly_eval coeffs x.

Fixpoint he_poly_deriv_eval_aux (coeffs : list Z) (x : fp64) (power : nat) : fp64 :=
  match coeffs with
  | [] => 0%R
  | coeff :: tl =>
      (match power with
       | O => 0%R
       | S p => (IZR (Z.of_nat (S p)) * IZR coeff * he_pow_nat x p)%R
       end) +
      he_poly_deriv_eval_aux tl x (S power)
  end.

Definition he_poly_deriv_eval (coeffs : list Z) (x : fp64) : fp64 :=
  he_poly_deriv_eval_aux coeffs x 0%nat.

Definition he_poly_within_tol (coeffs : list Z) (x tol : fp64) : Prop :=
  Rabs (he_poly_eval coeffs x) <= tol.

Definition he_has_real_root (coeffs : list Z) : Prop :=
  exists root : fp64, he_poly_eval coeffs root = 0%R.

Definition he_newton_step (coeffs : list Z) (x next_x : fp64) : Prop :=
  let value := he_poly_eval coeffs x in
  let deriv := he_poly_deriv_eval coeffs x in
  deriv <> 0%R /\
  next_x = (x - value / deriv)%R.

Inductive he_newton_reaches (coeffs : list Z) : nat -> fp64 -> Prop :=
| he_newton_reaches_zero :
    he_newton_reaches coeffs 0%nat 0%R
| he_newton_reaches_step :
    forall steps x next_x,
      he_newton_reaches coeffs steps x ->
      he_newton_step coeffs x next_x ->
      he_newton_reaches coeffs (S steps) next_x.

Definition he_newton_safe_from_zero (coeffs : list Z) : Prop :=
  exists steps approx_root,
    he_newton_reaches coeffs steps approx_root /\
    he_poly_within_tol coeffs approx_root he_newton_tol.
