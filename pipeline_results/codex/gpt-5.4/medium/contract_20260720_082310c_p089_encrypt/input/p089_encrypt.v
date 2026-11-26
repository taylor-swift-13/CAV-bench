Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint encrypt_bytes (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs => ((x + 4 - 97) mod 26 + 97) :: encrypt_bytes xs
  end.
