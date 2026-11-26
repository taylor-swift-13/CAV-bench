From Coq Require Import ZArith List.
Require Import SimpleC.SL.SeparationLogic.

Import ListNotations.
Module Import C := naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Fixpoint derivative_tail (k: Z) (xs: list Z) : list Z :=
  match xs with
  | [] => []
  | x :: xs' => (k * x) :: derivative_tail (k + 1) xs'
  end.

Definition poly_derivative_coeffs (xs ys: list Z) : Prop :=
  match xs with
  | [] => ys = []
  | _ :: xs' => ys = derivative_tail 1 xs'
  end.

Definition float_array (p: addr) (n: Z) (coeffs: list Z) : Assertion :=
  andp (coq_prop (0 <= n /\ Zlength coeffs = n))
       match coeffs with
       | [] => emp
       | _ => C.IntArray.full p n coeffs
       end.
