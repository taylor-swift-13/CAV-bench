Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition is_prime (x : Z) : Prop :=
  1 < x /\ forall d : Z, 2 <= d < x -> x mod d <> 0.

Definition PrimeInList (p : Z) (l : list Z) : Prop :=
  In p l /\ is_prime p.

Definition NoPrimeInList (l : list Z) : Prop :=
  forall q : Z, In q l -> ~ is_prime q.

Definition LargestPrimeValue (p : Z) (l : list Z) : Prop :=
  (p = 0 /\ NoPrimeInList l) \/
  (PrimeInList p l /\ forall q : Z, PrimeInList q l -> q <= p).

Fixpoint digit_sum_aux (fuel : nat) (n : Z) : Z :=
  match fuel with
  | O => 0
  | S fuel' =>
      if Z.leb n 0 then 0 else Z.modulo n 10 + digit_sum_aux fuel' (Z.div n 10)
  end.

Definition digit_sum (n : Z) : Z :=
  digit_sum_aux (Z.to_nat n + 1)%nat n.
