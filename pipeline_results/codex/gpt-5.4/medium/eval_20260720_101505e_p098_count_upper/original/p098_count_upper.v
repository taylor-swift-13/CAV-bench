Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Local Open Scope Z_scope.

Definition p098_is_upper_vowel (c : Z) : bool :=
  if Z.eq_dec c 65 then true
  else if Z.eq_dec c 69 then true
  else if Z.eq_dec c 73 then true
  else if Z.eq_dec c 79 then true
  else if Z.eq_dec c 85 then true
  else false.

Fixpoint p098_count_upper_even_aux (i : Z) (s : list Z) : Z :=
  match s with
  | [] => 0
  | x :: xs =>
      (if Z.even i
       then if p098_is_upper_vowel x then 1 else 0
       else 0) + p098_count_upper_even_aux (i + 1) xs
  end.

Definition p098_count_upper_spec (s : list Z) : Z :=
  p098_count_upper_even_aux 0 s.
