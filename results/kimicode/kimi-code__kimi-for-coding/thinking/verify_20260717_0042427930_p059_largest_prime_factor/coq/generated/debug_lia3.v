Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Local Open Scope Z_scope.
Lemma t (x y : Z) : x < y -> x + 1 <= y.
Proof. lia. Qed.
