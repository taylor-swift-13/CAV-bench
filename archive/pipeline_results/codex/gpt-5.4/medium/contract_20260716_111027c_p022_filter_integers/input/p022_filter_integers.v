Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Local Open Scope Z_scope.

Fixpoint filter_integers_flat (flat : list Z) : list Z :=
  match flat with
  | ty :: value :: rest =>
      if Z.eq_dec ty 0
      then value :: filter_integers_flat rest
      else filter_integers_flat rest
  | _ => []
  end.

Definition FilterIntegersFlat (flat out : list Z) : Prop :=
  out = filter_integers_flat flat.
