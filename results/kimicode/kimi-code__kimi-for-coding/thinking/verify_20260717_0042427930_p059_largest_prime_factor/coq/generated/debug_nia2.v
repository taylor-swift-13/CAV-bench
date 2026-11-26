Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import IntLib.
Local Open Scope Z_scope.
Lemma t (i n : Z) : i * i <= n -> n <= INT_MAX -> i <= 46340.
Proof. intros. nia. Qed.
