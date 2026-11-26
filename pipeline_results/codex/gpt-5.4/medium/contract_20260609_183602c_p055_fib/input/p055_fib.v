Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Fixpoint fib_seq_fuel (fuel : nat) (n : Z) : Z :=
  match fuel with
  | O => 1
  | S fuel' =>
      if Z.leb n 1 then 1
      else fib_seq_fuel fuel' (n - 1) + fib_seq_fuel fuel' (n - 2)
  end.

Definition fib_seq (n : Z) : Z :=
  fib_seq_fuel (Z.to_nat n) n.
