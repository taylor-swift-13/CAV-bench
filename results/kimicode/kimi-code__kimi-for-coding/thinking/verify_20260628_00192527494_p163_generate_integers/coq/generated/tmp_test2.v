Require Import Coq.ZArith.ZArith.
Goal forall i, i % 2 = 0 -> exists k, i = 2 * k.
Proof.
  intros i H.
  unfold Z.modulo in H.
  Show.
Abort.
