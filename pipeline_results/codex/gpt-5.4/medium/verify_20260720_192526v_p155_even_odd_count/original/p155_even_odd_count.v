Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Arith.PeanoNat.

Import ListNotations.
Open Scope Z_scope.

Definition he_abs_spec (x r : Z) : Prop :=
  r = Z.abs x.

Fixpoint digits_of_nat_fuel (fuel n : nat) : list Z :=
  match fuel with
  | O => [0]
  | S fuel' =>
      if Nat.ltb n 10
      then [Z.of_nat n]
      else digits_of_nat_fuel fuel' (Nat.div n 10) ++ [Z.of_nat (Nat.modulo n 10)]
  end.

Definition decimal_digits_of_abs (x : Z) : list Z :=
  digits_of_nat_fuel (S (Z.to_nat (Z.abs x))) (Z.to_nat (Z.abs x)).

Fixpoint count_digits_with_parity (want_odd : bool) (ds : list Z) : Z :=
  match ds with
  | [] => 0
  | d :: ds' =>
      (if Bool.eqb (Z.odd d) want_odd then 1 else 0) +
      count_digits_with_parity want_odd ds'
  end.

Definition digits_count_by_parity (x : Z) : list Z :=
  [count_digits_with_parity false (decimal_digits_of_abs x);
   count_digits_with_parity true (decimal_digits_of_abs x)].
