Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
Require Import p059_largest_prime_factor.
Local Open Scope Z_scope.

Lemma foo : forall (n_pre n m : Z), n > m -> True.
Proof. intros. auto. Qed.
