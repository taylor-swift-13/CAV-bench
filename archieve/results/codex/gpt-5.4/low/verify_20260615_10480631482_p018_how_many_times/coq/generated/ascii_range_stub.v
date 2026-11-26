Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Local Open Scope Z_scope.

Definition ascii_range (l : list Z) : Prop :=
  Forall (fun x => 0 <= x <= 127) l.
