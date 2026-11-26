Require Import ZArith.
Require Import List.

Import ListNotations.
Open Scope Z_scope.

Definition is_upper_hex_digit (x : Z) : Prop :=
  (48 <= x <= 57) \/
  x = 65 \/
  x = 66 \/
  x = 67 \/
  x = 68 \/
  x = 69 \/
  x = 70.

Fixpoint hex_digit_string (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs => is_upper_hex_digit x /\ hex_digit_string xs
  end.

Definition is_prime_hex_digit (x : Z) : bool :=
  orb (Z.eqb x 50)
    (orb (Z.eqb x 51)
      (orb (Z.eqb x 53)
        (orb (Z.eqb x 55)
          (orb (Z.eqb x 66) (Z.eqb x 68))))).

Fixpoint count_prime_hex_digits (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs =>
      (if is_prime_hex_digit x then 1 else 0) + count_prime_hex_digits xs
  end.
