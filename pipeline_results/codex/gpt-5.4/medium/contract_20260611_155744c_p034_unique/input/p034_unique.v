Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.

Import ListNotations.
Open Scope Z_scope.

Definition prefix (n : Z) (l : list Z) : list Z :=
  firstn (Z.to_nat n) l.

Definition suffix (n : Z) (l : list Z) : list Z :=
  skipn (Z.to_nat n) l.

Definition contains_spec (l : list Z) (x ret : Z) : Prop :=
  (ret = 1 /\ In x l) \/ (ret = 0 /\ ~ In x l).

Definition sorted_nondecreasing (l : list Z) : Prop :=
  Sorted Z.le l.

Definition sorted_nonincreasing (l : list Z) : Prop :=
  Sorted (fun x y => y <= x) l.

Definition sort_int_array_spec
    (l : list Z) (size ascending : Z) (out_l : list Z) : Prop :=
  length out_l = length l /\
  suffix size out_l = suffix size l /\
  Permutation (prefix size out_l) (prefix size l) /\
  if Z.eqb ascending 0
  then sorted_nonincreasing (prefix size out_l)
  else sorted_nondecreasing (prefix size out_l).

Definition p034_unique_spec (input output : list Z) : Prop :=
  sorted_nondecreasing output /\
  NoDup output /\
  (forall x : Z, In x output <-> In x input).
