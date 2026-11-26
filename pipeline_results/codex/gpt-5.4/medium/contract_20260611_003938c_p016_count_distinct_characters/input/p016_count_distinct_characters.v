Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition lowercase_char (c : Z) : Z :=
  if ((65 <=? c) && (c <=? 90))%bool then c + 32 else c.

Fixpoint mem_Z (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | y :: ys => if Z.eqb x y then true else mem_Z x ys
  end.

Fixpoint count_distinct_normalized (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs =>
      let y := lowercase_char x in
      if mem_Z y (map lowercase_char xs)
      then count_distinct_normalized xs
      else 1 + count_distinct_normalized xs
  end.

Definition count_distinct_case_insensitive (l : list Z) : Z :=
  count_distinct_normalized l.
