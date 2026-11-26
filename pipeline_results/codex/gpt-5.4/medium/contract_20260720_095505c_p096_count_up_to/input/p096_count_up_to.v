From Coq Require Import ZArith Znumtheory Lists.List.

Import ListNotations.
Local Open Scope Z_scope.

Fixpoint p096_strictly_increasing (xs : list Z) : Prop :=
  match xs with
  | [] => True
  | x :: rest =>
      (forall y, In y rest -> x < y) /\
      p096_strictly_increasing rest
  end.

Definition p096_prime_list_below (n : Z) (xs : list Z) : Prop :=
  p096_strictly_increasing xs /\
  (forall x, In x xs -> 2 <= x < n /\ prime x) /\
  (forall x, 2 <= x < n /\ prime x -> In x xs).
