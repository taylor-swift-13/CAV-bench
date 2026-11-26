From Coq Require Import ZArith.
From Coq Require Import List.
From Coq Require Import Sorting.Permutation.

Import ListNotations.
Open Scope Z_scope.

Definition named_digit (x : Z) : Prop :=
  1 <= x <= 9.

Fixpoint filter_named_digits (xs : list Z) : list Z :=
  match xs with
  | [] => []
  | x :: xs' =>
      if Z_le_dec 1 x then
        if Z_le_dec x 9 then x :: filter_named_digits xs'
        else filter_named_digits xs'
      else filter_named_digits xs'
  end.

Fixpoint nonincreasing (xs : list Z) : Prop :=
  match xs with
  | [] => True
  | x :: xs' =>
      match xs' with
      | [] => True
      | y :: _ => x >= y /\ nonincreasing xs'
      end
  end.

Definition descending_filtered_digits (input output : list Z) : Prop :=
  Permutation output (filter_named_digits input) /\ nonincreasing output.

Definition digit_name_row (d : Z) : list Z :=
  match d with
  | 1 => [79; 110; 101; 0]
  | 2 => [84; 119; 111; 0]
  | 3 => [84; 104; 114; 101; 101; 0]
  | 4 => [70; 111; 117; 114; 0]
  | 5 => [70; 105; 118; 101; 0]
  | 6 => [83; 105; 120; 0]
  | 7 => [83; 101; 118; 101; 110; 0]
  | 8 => [69; 105; 103; 104; 116; 0]
  | 9 => [78; 105; 110; 101; 0]
  | _ => [0]
  end.

Definition digit_name_rows (digits : list Z) (rows : list (list Z)) : Prop :=
  rows = map digit_name_row digits.
