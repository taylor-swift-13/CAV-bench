Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.

Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Fixpoint zlist_of_string (s : string) : list Z :=
  match s with
  | EmptyString => []
  | String ch rest => Z.of_nat (nat_of_ascii ch) :: zlist_of_string rest
  end.

Definition ascii_i : Z := Z.of_nat (nat_of_ascii "i"%char).

Definition template_payload : list Z :=
  zlist_of_string "the number of odd elements in the string i of the input.".

Definition is_odd_digit_ascii (c : Z) : bool :=
  andb (Z.leb 48 c) (andb (Z.leb c 57) (Z.odd c)).

Fixpoint count_odd_digits_cstring (row : list Z) : Z :=
  match row with
  | [] => 0
  | c :: rest =>
      if Z.eqb c 0 then 0
      else (if is_odd_digit_ascii c then 1 else 0) + count_odd_digits_cstring rest
  end.

Fixpoint decimal_digits_rev_fuel (fuel : nat) (n : Z) : list Z :=
  match fuel with
  | O => [48]
  | S fuel' =>
      if Z.ltb n 10 then [48 + n]
      else (48 + Z.rem n 10) :: decimal_digits_rev_fuel fuel' (Z.div n 10)
  end.

Definition decimal_digits (n : Z) : list Z :=
  rev (decimal_digits_rev_fuel (Z.to_nat (Z.max 0 n + 1)) (Z.max 0 n)).

Fixpoint replace_i_with_digits (tpl digits : list Z) : list Z :=
  match tpl with
  | [] => []
  | c :: rest =>
      if Z.eqb c ascii_i then digits ++ replace_i_with_digits rest digits
      else c :: replace_i_with_digits rest digits
  end.

Definition odd_count_output_row (row : list Z) : list Z :=
  replace_i_with_digits template_payload (decimal_digits (count_odd_digits_cstring row)) ++ [0].

Definition odd_count_rows (rows : list (list Z)) : list (list Z) :=
  map odd_count_output_row rows.
