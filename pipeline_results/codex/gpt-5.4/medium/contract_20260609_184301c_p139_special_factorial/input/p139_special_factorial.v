(* spec/139 *)
(* def special_factorial(n):
"""The Brazilian factorial is defined as:
brazilian_factorial(n) = n! * (n-1)! * (n-2)! * ... * 1!
where n > 0

For example:
>>> special_factorial(4)
288

The function will receive an integer as input and should return the special
factorial of this integer.
""" *)

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Fixpoint factorial_fuel (fuel : nat) (n : Z) : Z :=
  match fuel with
  | O => 1
  | S fuel' =>
      if Z.leb n 1 then 1 else n * factorial_fuel fuel' (n - 1)
  end.

Fixpoint bfact_fuel (fuel : nat) (n : Z) : Z :=
  match fuel with
  | O => 1
  | S fuel' =>
      if Z.leb n 0 then 1
      else bfact_fuel fuel' (n - 1) * factorial_fuel (Z.to_nat n) n
  end.

Definition factorial (n : Z) : Z := factorial_fuel (Z.to_nat n) n.

Definition bfact_coq (n : Z) : Z := bfact_fuel (Z.to_nat n) n.

Definition problem_139_pre (n : Z) : Prop :=
  1 <= n <= 8.

Definition problem_139_spec (n r : Z) : Prop :=
  problem_139_pre n /\ r = bfact_coq n.
