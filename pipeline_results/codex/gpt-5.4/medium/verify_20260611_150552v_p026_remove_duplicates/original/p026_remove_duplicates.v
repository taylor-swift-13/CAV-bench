Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint count_occurrences (x : Z) (l : list Z) : Z :=
  match l with
  | [] => 0
  | y :: ys =>
      (if Z.eqb x y then 1 else 0) + count_occurrences x ys
  end.

Definition contains_spec (x : Z) (l : list Z) (ret : Z) : Prop :=
  (ret = 1 /\ In x l) \/ (ret = 0 /\ ~ In x l).

Fixpoint remove_duplicates_from (input remaining : list Z) : list Z :=
  match remaining with
  | [] => []
  | x :: xs =>
      if Z.eqb (count_occurrences x input) 1
      then x :: remove_duplicates_from input xs
      else remove_duplicates_from input xs
  end.

Definition remove_duplicates_model (input : list Z) : list Z :=
  remove_duplicates_from input input.

Definition problem_26_spec (input output : list Z) : Prop :=
  output = remove_duplicates_model input.
