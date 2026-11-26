Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import p063_fibfib.

Local Open Scope Z_scope.

Lemma fibfib_rec_test :
  forall i, 3 <= i -> fibfib i = fibfib (i - 1) + fibfib (i - 2) + fibfib (i - 3).
Proof.
  intros i Hi.
  unfold fibfib.
  destruct (Z.to_nat i) eqn:Hi_nat.
  { apply Z2Nat.inj_0 in Hi_nat; lia. }
  destruct n.
  { apply Nat.succ_inj in Hi_nat. }
Abort.
