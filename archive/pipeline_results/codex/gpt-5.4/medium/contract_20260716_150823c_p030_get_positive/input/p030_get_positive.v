Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint keep_positive (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs =>
      if Z_gt_dec x 0 then x :: keep_positive xs else keep_positive xs
  end.

Definition get_positive_result (src out : list Z) : Prop :=
  out = keep_positive src.
