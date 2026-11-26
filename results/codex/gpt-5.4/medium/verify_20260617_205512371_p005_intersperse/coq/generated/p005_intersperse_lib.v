Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Local Open Scope Z_scope.
Local Open Scope list.

Fixpoint intersperse_list (xs : list Z) (d : Z) : list Z :=
  match xs with
  | nil => nil
  | x :: xs' =>
      match xs' with
      | nil => x :: nil
      | _ => x :: d :: intersperse_list xs' d
      end
  end.
