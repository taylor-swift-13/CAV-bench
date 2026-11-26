Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
Require Import p059_largest_prime_factor.
Local Open Scope Z_scope.

Lemma entail4_pure :
  forall (n_pre n j : Z),
    n > j -> n % j = 0 -> 2 <= j -> j <= 46340 -> n <= n_pre -> n_pre <= INT_MAX ->
    lpf_while_inv n_pre n j -> lpf_while_inv n_pre (n ÷ j) j.
Proof.
  intros n_pre n j Hgt Hrem Hle2 Hle46340 Hlepre Hmax Hinv.
  destruct Hinv.
  Show.
Abort.
