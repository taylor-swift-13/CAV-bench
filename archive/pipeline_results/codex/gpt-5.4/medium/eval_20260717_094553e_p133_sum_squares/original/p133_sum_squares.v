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

Definition float_of_Z (z : Z) : float :=
  if (z <? 0)%Z then - (of_uint63 (of_Z (- z))) else of_uint63 (of_Z z).

Definition he_ceil_spec (x : fp64) (r : Z) : Prop :=
  is_finite x = true /\
  int_min <= r <= int_max /\
  (float_of_Z (r - 1) <? x)%float = true /\
  ((x <? float_of_Z r)%float = true \/ (x =? float_of_Z r)%float = true).

Definition he_ceil_list (l : list fp32) (cs : list Z) : Prop :=
  Forall2 he_ceil_spec l cs.

Fixpoint square_sum (cs : list Z) : Z :=
  match cs with
  | [] => 0
  | c :: cs' => c * c + square_sum cs'
  end.

Definition p133_sum_squares_pre (l : list fp32) : Prop :=
  exists cs,
    he_ceil_list l cs /\
    0 <= square_sum cs <= int_max.

Definition p133_sum_squares_spec (l : list fp32) (ret : Z) : Prop :=
  exists cs,
    he_ceil_list l cs /\
    ret = square_sum cs.
