Require Import Coq.ZArith.ZArith.
Open Scope Z_scope.
Goal forall x:Z, (if x <? 0 then 0 else x) = x.
Proof.
  intros.
  assert (H: x <? 0 = false) by admit.
  rewrite H. simpl. auto.
Admitted.
