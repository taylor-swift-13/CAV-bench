Require Import ZArith.
Require Import Bool.
Require Import PeanoNat.

Local Open Scope Z_scope.

Definition divisible_by_11_or_13 (x : Z) : bool :=
  Z.eqb (Z.modulo x 11) 0 || Z.eqb (Z.modulo x 13) 0.

Fixpoint count_sevens_fuel (fuel x : nat) : Z :=
  match fuel with
  | O => 0
  | S fuel' =>
      match x with
      | O => 0
      | _ =>
          (if Nat.eqb (Nat.modulo x 10) 7 then 1 else 0) +
          count_sevens_fuel fuel' (Nat.div x 10)
      end
  end.

Definition count_sevens_in_number (x : Z) : Z :=
  count_sevens_fuel (S (Z.to_nat x)) (Z.to_nat x).

Definition fizz_buzz_contribution (x : Z) : Z :=
  if divisible_by_11_or_13 x then count_sevens_in_number x else 0.

Fixpoint total_seven_count_below_nat (n : nat) : Z :=
  match n with
  | O => 0
  | S n' => total_seven_count_below_nat n' + fizz_buzz_contribution (Z.of_nat n')
  end.

Definition total_seven_count_below (n : Z) : Z :=
  total_seven_count_below_nat (Z.to_nat n).
