Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint count_occ_z (l : list Z) (x : Z) : Z :=
  match l with
  | [] => 0
  | y :: ys => (if Z.eq_dec y x then 1 else 0) + count_occ_z ys x
  end.
