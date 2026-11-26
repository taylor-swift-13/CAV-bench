Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import IntLib.
Local Open Scope Z_scope.
Lemma t (i : Z) : 2 <= i -> i <= 46341 -> i * i <= 2147483647 -> i <= INT_MAX - 1.
Proof. intros. nia. Qed.
