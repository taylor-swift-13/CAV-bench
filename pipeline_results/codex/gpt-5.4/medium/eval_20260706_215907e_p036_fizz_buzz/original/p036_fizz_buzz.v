Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint count_sevens_in_digits_fuel (fuel : nat) (x : Z) : Z :=
  match fuel with
  | O => 0
  | S fuel' =>
      if x <=? 0 then 0
      else
        (if Z.eqb (Z.rem x 10) 7 then 1 else 0) +
        count_sevens_in_digits_fuel fuel' (Z.quot x 10)
  end.

Definition count_sevens_in_digits (x : Z) : Z :=
  count_sevens_in_digits_fuel (Z.to_nat (Z.max 0 x)) x.

Definition divisible_by_11_or_13 (x : Z) : bool :=
  orb (Z.eqb (Z.rem x 11) 0) (Z.eqb (Z.rem x 13) 0).

Fixpoint fizz_buzz_count_upto (n : nat) : Z :=
  match n with
  | O => 0
  | S n' =>
      let x := Z.of_nat n' in
      fizz_buzz_count_upto n' +
      if divisible_by_11_or_13 x then count_sevens_in_digits x else 0
  end.

Definition fizz_buzz_count_36 (n : Z) : Z :=
  match n with
  | Zpos p => fizz_buzz_count_upto (Pos.to_nat p)
  | _ => 0
  end.
