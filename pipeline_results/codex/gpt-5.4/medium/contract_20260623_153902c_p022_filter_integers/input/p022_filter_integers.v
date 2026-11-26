From Coq Require Import ZArith List.

Import ListNotations.
Open Scope Z_scope.

Definition PY_INT_TAG : Z := 0.

Fixpoint filter_integer_values (tys ints : list Z) : list Z :=
  match tys, ints with
  | ty :: tys0, i :: ints0 =>
      if Z.eq_dec ty PY_INT_TAG
      then i :: filter_integer_values tys0 ints0
      else filter_integer_values tys0 ints0
  | _, _ => []
  end.
