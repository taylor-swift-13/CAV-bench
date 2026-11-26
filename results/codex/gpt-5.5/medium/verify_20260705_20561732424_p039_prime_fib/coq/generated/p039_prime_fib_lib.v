Require Import ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.EE.CAV.verify_20260705_20561732424_p039_prime_fib.deps.p039_prime_fib.

Open Scope Z_scope.

Definition problem_39_pre_z (n: Z) : Prop :=
  0 <= n /\ problem_39_pre (Z.to_nat n).

Definition prime_fib_spec (n r: Z) : Prop :=
  (n = 1 /\ r = 2) \/
  (n = 2 /\ r = 3) \/
  (n = 3 /\ r = 5) \/
  (n = 4 /\ r = 13) \/
  (n = 5 /\ r = 89).

Definition pf_state (count cur next: Z) : Prop :=
  (count = 0 /\ cur = 2 /\ next = 3) \/
  (count = 1 /\ cur = 3 /\ next = 5) \/
  (count = 2 /\ cur = 5 /\ next = 8) \/
  (count = 3 /\ cur = 8 /\ next = 13) \/
  (count = 3 /\ cur = 13 /\ next = 21) \/
  (count = 4 /\ cur = 21 /\ next = 34) \/
  (count = 4 /\ cur = 34 /\ next = 55) \/
  (count = 4 /\ cur = 55 /\ next = 89) \/
  (count = 4 /\ cur = 89 /\ next = 144).
