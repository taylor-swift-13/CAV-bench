Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import SimpleC.SL.FloatLib.

Import ListNotations.
Open Scope Z_scope.

Fixpoint derivative_tail (xs : list fp32) (k : Z) : list fp32 :=
  match xs with
  | [] => []
  | x :: tl => fp32_mul (Z_to_fp32 k) x :: derivative_tail tl ((k + 1)%Z)
  end.

Definition derivative_coeffs (xs : list fp32) : list fp32 :=
  match xs with
  | [] => []
  | _ :: tl => derivative_tail tl 1
  end.

Definition DerivativeCoeffs (xs ys : list fp32) : Prop :=
  ys = derivative_coeffs xs.

Definition FloatArrayModel (p n : Z) (xs : list fp32) : Prop :=
  (0 <= n)%Z /\
  Zlength xs = n /\
  (n = 0%Z \/ p <> 0%Z).
