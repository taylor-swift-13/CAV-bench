Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.

Import ListNotations.
Open Scope Z_scope.

Definition zlength {A : Type} (l : list A) : Z :=
  Z.of_nat (length l).

Fixpoint sorted_ascending_tail (prev : Z) (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs => prev <= x /\ sorted_ascending_tail x xs
  end.

Definition sorted_ascending (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs => sorted_ascending_tail x xs
  end.

Fixpoint sorted_descending_tail (prev : Z) (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs => prev >= x /\ sorted_descending_tail x xs
  end.

Definition sorted_descending (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs => sorted_descending_tail x xs
  end.

Fixpoint last_Z (default : Z) (l : list Z) : Z :=
  match l with
  | [] => default
  | [x] => x
  | _ :: xs => last_Z default xs
  end.

Definition direction_sorted (ascending : Z) (l : list Z) : Prop :=
  (ascending = 1 /\ sorted_ascending l) \/
  (ascending = 0 /\ sorted_descending l).

Definition sort_int_array_spec
    (l : list Z) (size : Z) (ascending : Z) (out_l : list Z) : Prop :=
  exists prefix suffix sorted_prefix,
    l = prefix ++ suffix /\
    zlength prefix = size /\
    out_l = sorted_prefix ++ suffix /\
    Permutation prefix sorted_prefix /\
    direction_sorted ascending sorted_prefix.

Definition sort_array_result (l out_l : list Z) : Prop :=
  Permutation l out_l /\
  zlength out_l = zlength l /\
  match l with
  | [] => out_l = []
  | x :: _ =>
      if Z.odd (x + last_Z x l)
      then sorted_ascending out_l
      else sorted_descending out_l
  end.
