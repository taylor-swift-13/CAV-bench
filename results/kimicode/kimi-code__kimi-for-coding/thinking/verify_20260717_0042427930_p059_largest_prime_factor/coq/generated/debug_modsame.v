Require Import Coq.ZArith.ZArith.
Open Scope Z_scope.
Goal forall a:Z, a <> 0 -> a mod a = 0.
Proof. intros. rewrite Z.mod_same. auto. lia. Qed.
