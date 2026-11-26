Require Import ZArith.
Require Import List.
Require Import Uint63.
Require Import Floats.PrimFloat.

Import ListNotations.
Open Scope Z_scope.
Open Scope float_scope.

Notation fp32 := float.
Notation fp64 := float.

Definition int_max : Z := 2147483647.
Definition int_min : Z := -2147483648.
Definition ll_max : Z := 9223372036854775807.

Definition float_of_Z (z : Z) : float :=
  if (z <? 0)%Z then - (of_uint63 (of_Z (- z))) else of_uint63 (of_Z z).

Definition half : float := 0.5.
Definition eps : float := 1e-4.

Definition he_round_spec (x : fp64) (r : Z) : Prop :=
  is_finite x = true /\
  int_min <= r <= int_max /\
  match Z.compare r 0 with
  | Lt =>
      (((float_of_Z r - half) <? x)%float = true \/
       ((float_of_Z r - half) =? x)%float = true) /\
      ((x <? (float_of_Z r + half))%float = true \/
       (x =? (float_of_Z r + half))%float = true)
  | Eq =>
      ((- half) <? x)%float = true /\
      (x <? half)%float = true
  | Gt =>
      ((float_of_Z r - half) <? x)%float = true /\
      ((x <? (float_of_Z r + half))%float = true \/
       (x =? (float_of_Z r + half))%float = true)
  end.

Definition accepted_odd_square_value (x : fp32) (r : Z) : Prop :=
  he_round_spec x r /\
  (0.0 <? x)%float = true /\
  Z.odd r = true /\
  ((x - float_of_Z r) <? eps)%float = true /\
  0 <= (r * r)%Z <= int_max.

Definition odd_square_contrib (x : fp32) (r contrib : Z) : Prop :=
  (accepted_odd_square_value x r /\ contrib = (r * r)%Z) \/
  (~ accepted_odd_square_value x r /\ contrib = 0%Z).

Fixpoint sum_Z_list (l : list Z) : Z :=
  match l with
  | [] => 0%Z
  | x :: xs => (x + sum_Z_list xs)%Z
  end.

Fixpoint Forall3_odd_square_contrib
    (xs : list fp32) (rs contribs : list Z) : Prop :=
  match xs, rs, contribs with
  | [], [], [] => True
  | x :: xs', r :: rs', contrib :: contribs' =>
      odd_square_contrib x r contrib /\
      Forall3_odd_square_contrib xs' rs' contribs'
  | _, _, _ => False
  end.

Definition p151_double_the_difference_pre (l : list fp32) : Prop :=
  exists rs contribs,
    Forall2 he_round_spec l rs /\
    Forall3_odd_square_contrib l rs contribs /\
    0 <= sum_Z_list contribs <= ll_max.

Definition p151_double_the_difference_spec (l : list fp32) (ret : Z) : Prop :=
  exists rs contribs,
    Forall2 he_round_spec l rs /\
    Forall3_odd_square_contrib l rs contribs /\
    ret = sum_Z_list contribs.
