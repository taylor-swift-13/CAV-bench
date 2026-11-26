Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
Require Import Logic.LogicGenerator.demo932.Interface.

Open Scope Z_scope.

Definition divides (d n : Z) : Prop :=
  exists k : Z, n = d * k.

Definition is_prime (n : Z) : Prop :=
  1 < n /\
  forall d : Z, 1 < d < n -> ~ divides d n.

Definition problem_75_pre (a : Z) : Prop :=
  0 <= a < 100.

Definition is_multiply_prime_value (a : Z) : Prop :=
  exists p q r : Z,
    is_prime p /\
    is_prime q /\
    is_prime r /\
    a = p * q * r.

Definition problem_75_spec (a : Z) (b : bool) : Prop :=
  (is_multiply_prime_value a <-> b = true).
