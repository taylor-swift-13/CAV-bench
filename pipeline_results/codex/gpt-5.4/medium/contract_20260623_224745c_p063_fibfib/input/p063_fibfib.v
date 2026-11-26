Require Import Coq.ZArith.ZArith.

Open Scope Z_scope.

Fixpoint fibfib_aux (k : nat) (a b c : Z) : Z :=
  match k with
  | O => c
  | S k' => fibfib_aux k' b c (a + b + c)
  end.

Definition fibfib_nat (n : nat) : Z :=
  match n with
  | O => 0
  | S O => 0
  | S (S k) => fibfib_aux k 0 0 1
  end.

Definition fibfib (n : Z) : Z :=
  fibfib_nat (Z.to_nat n).
