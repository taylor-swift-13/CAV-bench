Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition problem_156_pre (number : Z) : Prop :=
  1 <= number <= 1000.

Definition roman_digit_list (one ten five digit : Z) : list Z :=
  match digit with
  | 0 => []
  | 1 => [one]
  | 2 => [one; one]
  | 3 => [one; one; one]
  | 4 => [one; five]
  | 5 => [five]
  | 6 => [five; one]
  | 7 => [five; one; one]
  | 8 => [five; one; one; one]
  | 9 => [one; ten]
  | _ => []
  end.

Definition roman_digit
  (one ten five digit : Z) (chunk : list Z) : Prop :=
  chunk = roman_digit_list one ten five digit.

Definition roman_thousand_list (number : Z) : list Z :=
  if Z.eqb number 1000 then [109] else [].

Definition roman_thousand (number : Z) (out_l : list Z) : Prop :=
  out_l = roman_thousand_list number.

Definition roman_output_list (number : Z) : list Z :=
  roman_thousand_list number ++
  roman_digit_list 99 109 100 ((number / 100) mod 10) ++
  roman_digit_list 120 99 108 ((number / 10) mod 10) ++
  roman_digit_list 105 120 118 (number mod 10).

Definition problem_156_spec (number : Z) (output : list Z) : Prop :=
  1 <= number <= 1000 /\
  output = roman_output_list number.
