Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition zlength {A} (l : list A) : Z := Z.of_nat (length l).

Definition zprefix {A} (n : Z) (l : list A) : list A :=
  firstn (Z.to_nat (Z.max 0 n)) l.

Definition zsuffix {A} (n : Z) (l : list A) : list A :=
  skipn (Z.to_nat (Z.max 0 n)) l.

Definition nondecreasing (l : list Z) : Prop :=
  forall i j,
    0 <= i /\ i <= j /\ j < zlength l ->
    nth (Z.to_nat i) l 0 <= nth (Z.to_nat j) l 0.

Definition nonincreasing (l : list Z) : Prop :=
  forall i j,
    0 <= i /\ i <= j /\ j < zlength l ->
    nth (Z.to_nat j) l 0 <= nth (Z.to_nat i) l 0.

Definition sort_int_array_spec
    (l : list Z) (size : Z) (ascending : Z) (out_l : list Z) : Prop :=
  zlength out_l = zlength l /\
  zsuffix size out_l = zsuffix size l /\
  Permutation (zprefix size out_l) (zprefix size l) /\
  ((ascending <> 0 /\ nondecreasing (zprefix size out_l)) \/
   (ascending = 0 /\ nonincreasing (zprefix size out_l))).

Definition collatz_step (x y : Z) : Prop :=
  (Z.even x = true /\ y = Z.div x 2) \/
  (Z.odd x = true /\ y = 3 * x + 1).

Inductive CollatzTrace : Z -> list Z -> Prop :=
| collatz_trace_one :
    CollatzTrace 1 [1]
| collatz_trace_step :
    forall x y tl,
      1 < x ->
      collatz_step x y ->
      CollatzTrace y tl ->
      CollatzTrace x (x :: tl).

Definition odd_members (l : list Z) : list Z :=
  filter (fun x => Z.odd x) l.

Definition collatz_step_safe (x : Z) : Prop :=
  0 < x /\ (Z.odd x = true -> x <= 715827882).

Definition p123_get_odd_collatz_pre (n : Z) : Prop :=
  exists trace,
    CollatzTrace n trace /\
    Forall collatz_step_safe trace /\
    zlength (odd_members trace) <= 1024.

Definition p123_get_odd_collatz_spec (n : Z) (out_l : list Z) : Prop :=
  exists trace,
    CollatzTrace n trace /\
    sort_int_array_spec (odd_members trace) (zlength (odd_members trace)) 1 out_l.
