Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.

Local Open Scope Z_scope.

Definition zlength_129 {A} (xs : list A) : Z :=
  Z.of_nat (length xs).

Fixpoint nth_default_129 {A} (xs : list A) (n : nat) (d : A) : A :=
  match xs, n with
  | [], _ => d
  | x :: _, O => x
  | _ :: xs', S n' => nth_default_129 xs' n' d
  end.

Definition znth_129 {A} (i : Z) (xs : list A) (d : A) : A :=
  nth_default_129 xs (Z.to_nat i) d.

Definition coord_129 := (Z * Z)%type.

Definition row_at_129 (rows : list (list Z)) (x : Z) : list Z :=
  znth_129 x rows [].

Definition value_at_129 (rows : list (list Z)) (p : coord_129) : Z :=
  znth_129 (snd p) (row_at_129 rows (fst p)) 0.

Definition in_bounds_129 (n : Z) (p : coord_129) : Prop :=
  0 <= fst p /\ fst p < n /\ 0 <= snd p /\ snd p < n.

Definition adjacent_129 (p q : coord_129) : Prop :=
  (fst p = fst q /\ (snd p = snd q + 1 \/ snd q = snd p + 1)) \/
  (snd p = snd q /\ (fst p = fst q + 1 \/ fst q = fst p + 1)).

Fixpoint flatten_129 (rows : list (list Z)) : list Z :=
  match rows with
  | [] => []
  | row :: rest => row ++ flatten_129 rest
  end.

Definition SquareGrid129 (n : Z) (rows : list (list Z)) : Prop :=
  zlength_129 rows = n /\
  (forall i, 0 <= i < n -> zlength_129 (row_at_129 rows i) = n).

Definition PermutationGrid129 (n : Z) (rows : list (list Z)) : Prop :=
  SquareGrid129 n rows /\
  (forall v, 1 <= v <= n * n -> count_occ Z.eq_dec (flatten_129 rows) v = 1%nat) /\
  (forall v, count_occ Z.eq_dec (flatten_129 rows) v <> 0%nat -> 1 <= v <= n * n).

Definition NeighborOfOne129 (n : Z) (rows : list (list Z)) (q : coord_129) : Prop :=
  in_bounds_129 n q /\
  exists p,
    in_bounds_129 n p /\
    value_at_129 rows p = 1 /\
    adjacent_129 p q.

Definition MinNeighborValue129 (n : Z) (rows : list (list Z)) (m : Z) : Prop :=
  exists q,
    NeighborOfOne129 n rows q /\
    value_at_129 rows q = m /\
    (forall q', NeighborOfOne129 n rows q' -> m <= value_at_129 rows q').

Definition AlternatingMinPath129 (k m : Z) (values : list Z) : Prop :=
  zlength_129 values = k /\
  (forall i,
    0 <= i < k ->
    znth_129 i values 0 = if Z.even i then 1 else m).

Definition MinPathValues129 (n : Z) (rows : list (list Z)) (k : Z) (values : list Z) : Prop :=
  exists m,
    MinNeighborValue129 n rows m /\
    AlternatingMinPath129 k m values.
