Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Open Scope Z_scope.
Lemma test : forall (n n_pre i : Z), i * i <= n -> n <= n_pre -> n_pre <= 2147483647 -> i <= 46341 -> i <= 46340.
Proof. intros. nia. Qed.
