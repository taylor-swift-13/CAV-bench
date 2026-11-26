Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.

Import ListNotations.
Open Scope Z_scope.

Definition flip_case_char (x : Z) : Z :=
  if (97 <=? x) && (x <=? 122) then x - 32
  else if (65 <=? x) && (x <=? 90) then x + 32
  else x.

Fixpoint flip_case_list (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs => flip_case_char x :: flip_case_list xs
  end.
