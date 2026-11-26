Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import IntLib.
Local Open Scope Z_scope.
Lemma t (i: Z) : 2 <= i -> i <= 46341 -> i + 1 <= INT_MAX.
Proof. intros. nia. Qed.
