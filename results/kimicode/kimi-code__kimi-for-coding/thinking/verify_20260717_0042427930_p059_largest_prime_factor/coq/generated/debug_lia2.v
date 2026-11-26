Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Local Open Scope Z_scope.
Lemma t (i : Z) : 2 <= i -> i <= 10 -> i + 1 <= 10.
Proof. lia. Qed.
