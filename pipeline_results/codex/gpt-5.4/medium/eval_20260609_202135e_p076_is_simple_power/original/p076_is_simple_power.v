Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Fixpoint pow_z (base : Z) (k : nat) : Z :=
  match k with
  | O => 1
  | S k' => base * pow_z base k'
  end.

Definition simple_power (x n : Z) : Prop :=
  exists k : nat, pow_z n k = x.

Definition problem_76_pre (x n : Z) : Prop :=
  1 <= x /\ 1 <= n.

Definition problem_76_spec (x n r : Z) : Prop :=
  problem_76_pre x n /\
  ((r = 1 /\ simple_power x n) \/
   (r = 0 /\ ~ simple_power x n)).
