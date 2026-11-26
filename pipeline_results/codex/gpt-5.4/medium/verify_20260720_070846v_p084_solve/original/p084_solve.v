Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition digit_sum_decimal (n : Z) : Z :=
  Z.modulo n 10 +
  Z.modulo (Z.div n 10) 10 +
  Z.modulo (Z.div n 100) 10 +
  Z.modulo (Z.div n 1000) 10 +
  Z.modulo (Z.div n 10000) 10.

Definition bit_char (b : Z) : Z :=
  48 + b.

Fixpoint binary_chars_fixed (width : nat) (n : Z) : list Z :=
  match width with
  | O => []
  | S width' =>
      binary_chars_fixed width' (Z.div n 2) ++ [bit_char (Z.modulo n 2)]
  end.

Fixpoint drop_leading_zero_chars (xs : list Z) : list Z :=
  match xs with
  | [] => []
  | x :: xs' =>
      if Z.eqb x 48 then drop_leading_zero_chars xs' else x :: xs'
  end.

Definition binary_chars_of_nonneg (n : Z) : list Z :=
  let xs := drop_leading_zero_chars (binary_chars_fixed 6 (Z.max 0 n)) in
  match xs with
  | [] => [48]
  | _ => xs
  end.
