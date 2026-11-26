Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition nondecreasing (l : list Z) : Prop := Sorted Z.le l.

Definition nonincreasing (l : list Z) : Prop := Sorted (fun x y => y <= x) l.

Definition ztake (n : Z) (l : list Z) : list Z :=
  firstn (Z.to_nat n) l.

Definition zdrop (n : Z) (l : list Z) : list Z :=
  skipn (Z.to_nat n) l.

Definition sorted_in_direction (ascending : Z) (l : list Z) : Prop :=
  match ascending with
  | 0 => nonincreasing l
  | 1 => nondecreasing l
  | _ => False
  end.

Definition sort_int_array_spec
           (input : list Z)
           (size ascending : Z)
           (output : list Z) : Prop :=
  0 <= size /\
  size <= Z.of_nat (length input) /\
  length output = length input /\
  zdrop size output = zdrop size input /\
  Permutation (ztake size output) (ztake size input) /\
  sorted_in_direction ascending (ztake size output).

Definition HasSecondSmallest (l : list Z) (x : Z) : Prop :=
  In x l /\
  exists m,
    In m l /\
    m < x /\
    (forall y, In y l -> m <= y) /\
    (forall y, In y l -> y <> m -> x <= y).

Definition NoSecondSmallest (l : list Z) : Prop :=
  ~ exists x, HasSecondSmallest l x.

Definition p090_next_smallest_spec (l : list Z) (ret : Z) : Prop :=
  (ret = -1 /\ NoSecondSmallest l) \/
  HasSecondSmallest l ret.
