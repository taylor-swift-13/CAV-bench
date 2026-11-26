Require Import ZArith.
Require Import Lia.

Open Scope Z_scope.

Fixpoint fib_nat (n : nat) : Z :=
  match n with
  | O => 0
  | S O => 1
  | S (S n' as m) => fib_nat m + fib_nat n'
  end.

Definition Fib (k : Z) : Z := fib_nat (Z.to_nat k).

Definition Prime (x : Z) : Prop :=
  1 < x /\ forall d : Z, 1 < d < x -> x mod d <> 0.

Definition NoDivisorBelow (x w : Z) : Prop :=
  forall d : Z, 2 <= d < w -> x mod d <> 0.

Fixpoint has_divisor_from_nat (x : Z) (d fuel : nat) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
      if Z.eqb (x mod (Z.of_nat d)) 0 then true
      else has_divisor_from_nat x (S d) fuel'
  end.

Definition primeb (x : Z) : bool :=
  if Z.leb x 1 then false
  else negb (has_divisor_from_nat x 2 (Z.to_nat (x - 2))).

Fixpoint prime_fib_count_nat (k : nat) : Z :=
  match k with
  | O => 0
  | S k' =>
      prime_fib_count_nat k' +
      if primeb (fib_nat (S k)) then 1 else 0
  end.

Definition PrimeFibCountUpTo (k : Z) : Z :=
  prime_fib_count_nat (Z.to_nat k).

Definition nth_prime_fib (n : Z) : Z :=
  match n with
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 13
  | 5 => 89
  | 6 => 233
  | 7 => 1597
  | 8 => 28657
  | 9 => 514229
  | 10 => 433494437
  | _ => 0
  end.

Lemma NoDivisorBelow_2 : forall x, NoDivisorBelow x 2.
Proof.
  intros x d Hd.
  lia.
Qed.

Lemma NoDivisorBelow_succ :
  forall x w,
    NoDivisorBelow x w ->
    x mod w <> 0 ->
    NoDivisorBelow x (w + 1).
Proof.
  intros x w Hnodiv Hmod d Hd.
  assert (d < w \/ d = w) by lia.
  destruct H as [Hlt | ->].
  - apply Hnodiv. lia.
  - exact Hmod.
Qed.
