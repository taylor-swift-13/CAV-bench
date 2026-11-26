Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
Open Scope Z_scope.
Goal forall i:Z, i*i <= 2147483647 -> i+1 <= 2147483647.
Proof. intros. psatz Z. Qed.
