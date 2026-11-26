Require Import List ZArith Lia.
Goal forall c:Z, In c (1::2::3::nil) -> c > 0.
Proof.
  intros c Hc. simpl in Hc.
  repeat (destruct Hc as [Hc | Hc]; [subst c; lia |]).
  destruct Hc.
Qed.
