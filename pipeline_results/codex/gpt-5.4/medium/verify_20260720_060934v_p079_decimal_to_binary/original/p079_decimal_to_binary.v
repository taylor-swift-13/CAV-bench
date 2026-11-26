From Coq Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.

Fixpoint binary_digits_pos (p : positive) : list Z :=
  match p with
  | xH => [49]
  | xO p' => binary_digits_pos p' ++ [48]
  | xI p' => binary_digits_pos p' ++ [49]
  end.

Definition decimal_binary_digits (n : Z) : list Z :=
  match n with
  | Z0 => [48]
  | Zpos p => binary_digits_pos p
  | Zneg _ => []
  end.

Definition decimal_to_binary_chars (n : Z) : list Z :=
  100 :: 98 :: decimal_binary_digits n ++ [100; 98; 0].
