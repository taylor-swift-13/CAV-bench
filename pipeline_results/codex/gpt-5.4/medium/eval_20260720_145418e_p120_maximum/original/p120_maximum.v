Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.

Import ListNotations.
Open Scope Z_scope.

Definition Zlength {A : Type} (l : list A) : Z :=
  Z.of_nat (length l).

Definition sublist {A : Type} (lo hi : Z) (l : list A) : list A :=
  firstn (Z.to_nat (hi - lo)) (skipn (Z.to_nat lo) l).

Fixpoint zcount (x : Z) (l : list Z) : Z :=
  match l with
  | [] => 0
  | y :: ys => (if Z.eq_dec x y then 1 else 0) + zcount x ys
  end.

Definition same_multiset (l1 l2 : list Z) : Prop :=
  forall x, zcount x l1 = zcount x l2.

Fixpoint sorted_nondecreasing (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs =>
      match xs with
      | [] => True
      | y :: _ => x <= y /\ sorted_nondecreasing xs
      end
  end.

Definition sorted_in_direction (ascending : Z) (l : list Z) : Prop :=
  (ascending = 1 /\ sorted_nondecreasing l) \/
  (ascending = 0 /\ sorted_nondecreasing (rev l)).

Definition sort_int_array_spec
           (l : list Z) (size ascending : Z) (out_l : list Z) : Prop :=
  exists prefix suffix sorted_prefix,
    l = prefix ++ suffix /\
    Zlength prefix = size /\
    out_l = sorted_prefix ++ suffix /\
    Zlength sorted_prefix = size /\
    same_multiset sorted_prefix prefix /\
    sorted_in_direction ascending sorted_prefix.

Definition p120_maximum_spec (l : list Z) (k : Z) (out_l : list Z) : Prop :=
  exists sorted_l,
    sort_int_array_spec l (Zlength l) 1 sorted_l /\
    out_l = sublist (Zlength l - k) (Zlength l) sorted_l.
