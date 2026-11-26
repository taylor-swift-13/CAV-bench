Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.

Open Scope Z_scope.

Fixpoint fib_nat (k : nat) : Z :=
  match k with
  | O => 0
  | S O => 1
  | S (S k' as k1) => fib_nat k1 + fib_nat k'
  end.

Fixpoint has_divisor_from (z : Z) (d fuel : nat) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
      let dz := Z.of_nat d in
      if Z.leb z dz then false
      else if Z.eqb (z mod dz) 0 then true
      else has_divisor_from z (S d) fuel'
  end.

Definition primeb (z : Z) : bool :=
  if Z.leb z 1 then false else negb (has_divisor_from z 2 (Z.to_nat z)).

Definition prime_fib_indexb (k : nat) : bool :=
  primeb (fib_nat k).

Fixpoint count_prime_fib_upto (k : nat) : Z :=
  match k with
  | O => if prime_fib_indexb O then 1 else 0
  | S k' =>
      count_prime_fib_upto k' +
      if prime_fib_indexb (S k') then 1 else 0
  end.

Definition problem_39_spec (n output : Z) : Prop :=
  exists k : nat,
    1 <= n /\
    fib_nat k = output /\
    prime_fib_indexb k = true /\
    count_prime_fib_upto k = n.
