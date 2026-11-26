From Coq Require Import Floats.PrimFloat.
From Coq Require Import Lists.List.

Import ListNotations.

Definition fp32 := float.

Fixpoint derivative_coeffs_aux (k : fp32) (xs : list fp32) : list fp32 :=
  match xs with
  | [] => []
  | x :: xs' => mul k x :: derivative_coeffs_aux (add k one) xs'
  end.

Definition DerivativeCoeffs (xs ys : list fp32) : Prop :=
  ys =
    match xs with
    | [] => []
    | _ :: tl => derivative_coeffs_aux one tl
    end.
