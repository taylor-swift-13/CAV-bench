Require Import Coq.ZArith.ZArith.

Open Scope Z_scope.

Fixpoint fib4_steps (k : nat) : Z * Z * Z * Z :=
  match k with
  | O => (0, 0, 2, 0)
  | S k' =>
      let '(a, b, c, d) := fib4_steps k' in
      (b, c, d, a + b + c + d)
  end.

Definition fib4_nat (n : nat) : Z :=
  match n with
  | O => 0
  | S O => 0
  | S (S O) => 2
  | S (S (S k)) =>
      let '(_, _, _, d) := fib4_steps k in
      d
  end.

Definition fib4_value (n : Z) : Z :=
  fib4_nat (Z.to_nat n).
