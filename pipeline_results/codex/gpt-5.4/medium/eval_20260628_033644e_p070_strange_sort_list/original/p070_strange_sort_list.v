From Coq Require Import ZArith List Bool Sorting.Permutation.

Import ListNotations.
Open Scope Z_scope.

Definition zlen {A} (l : list A) : Z :=
  Z.of_nat (length l).

Definition nth_Z (l : list Z) (i : Z) : Z :=
  nth (Z.to_nat i) l 0.

Fixpoint nondecreasing (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: l0 =>
      match l0 with
      | [] => True
      | y :: _ => x <= y /\ nondecreasing l0
      end
  end.

Fixpoint nonincreasing (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: l0 =>
      match l0 with
      | [] => True
      | y :: _ => y <= x /\ nonincreasing l0
      end
  end.

Definition prefix_part {A} (size : Z) (l : list A) : list A :=
  firstn (Z.to_nat size) l.

Definition suffix_part {A} (size : Z) (l : list A) : list A :=
  skipn (Z.to_nat size) l.

Definition sorted_in_direction (ascending : Z) (l : list Z) : Prop :=
  if Z.eqb ascending 0 then nonincreasing l else nondecreasing l.

Definition sort_int_array_spec
    (l : list Z) (size ascending : Z) (out_l : list Z) : Prop :=
  zlen out_l = zlen l /\
  suffix_part size out_l = suffix_part size l /\
  Permutation (prefix_part size out_l) (prefix_part size l) /\
  sorted_in_direction ascending (prefix_part size out_l).

Definition strange_reordered_from_sorted
    (sorted_l out_l : list Z) : Prop :=
  zlen out_l = zlen sorted_l /\
  forall k,
    0 <= k < zlen sorted_l ->
    nth_Z out_l k =
      if Z.even k
      then nth_Z sorted_l (Z.div k 2)
      else nth_Z sorted_l (zlen sorted_l - 1 - Z.div k 2).

Definition p070_strange_sort_list_spec
    (l out_l : list Z) : Prop :=
  exists sorted_l,
    sort_int_array_spec l (zlen l) 1 sorted_l /\
    strange_reordered_from_sorted sorted_l out_l.
