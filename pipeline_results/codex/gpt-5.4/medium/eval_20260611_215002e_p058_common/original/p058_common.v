Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.

Import ListNotations.
Open Scope Z_scope.

Fixpoint increasing (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: tl =>
      match tl with
      | [] => True
      | y :: _ => x <= y /\ increasing tl
      end
  end.

Definition contains_spec (l : list Z) (x ret : Z) : Prop :=
  (ret = 0 \/ ret = 1) /\ (ret = 1 <-> In x l).

Definition sort_prefix (ascending : Z) (l : list Z) : Prop :=
  if Z.eqb ascending 1 then increasing l else increasing (rev l).

Definition sort_int_array_spec
    (input : list Z) (size ascending : Z) (out : list Z) : Prop :=
  length out = length input /\
  Permutation (firstn (Z.to_nat size) input) (firstn (Z.to_nat size) out) /\
  sort_prefix ascending (firstn (Z.to_nat size) out) /\
  skipn (Z.to_nat size) out = skipn (Z.to_nat size) input.

Definition common_elements_spec
    (l1 l2 result : list Z) : Prop :=
  increasing result /\
  NoDup result /\
  forall x : Z, In x result <-> In x l1 /\ In x l2.
