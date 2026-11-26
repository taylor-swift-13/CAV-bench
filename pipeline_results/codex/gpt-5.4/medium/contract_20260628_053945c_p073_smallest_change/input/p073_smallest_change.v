Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition mirrored_pair_span (l : list Z) : nat :=
  Nat.div (length l) 2.

Definition mirrored_left_half (l : list Z) : list Z :=
  firstn (mirrored_pair_span l) l.

Definition mirrored_right_half_rev (l : list Z) : list Z :=
  firstn (mirrored_pair_span l) (rev l).

Fixpoint mismatch_count (left right : list Z) : Z :=
  match left, right with
  | x :: left', y :: right' =>
      (if Z.eqb x y then 0 else 1) + mismatch_count left' right'
  | _, _ => 0
  end.

Definition smallest_change_count (l : list Z) : Z :=
  mismatch_count (mirrored_left_half l) (mirrored_right_half_rev l).
