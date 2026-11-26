Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope list.

Fixpoint intersperse_list (l : list Z) (d : Z) : list Z :=
  match l with
  | [] => []
  | [x] => [x]
  | x :: xs => x :: d :: intersperse_list xs d
  end.
