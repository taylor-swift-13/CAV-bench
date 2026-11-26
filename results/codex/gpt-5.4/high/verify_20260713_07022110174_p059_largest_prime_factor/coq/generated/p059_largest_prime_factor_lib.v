Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
Require Export Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.

Local Open Scope Z_scope.

Definition HasFactorBetween (x lo hi : Z) : Prop :=
  exists k, lo <= k /\ k < hi /\ Z.divide k x.

Definition PrimeDivisorBound (x hi : Z) : Prop :=
  forall p, prime p -> Z.divide p x -> p < hi.

Definition LargestPrimeFactor (x ans : Z) : Prop :=
  prime ans /\ Z.divide ans x /\
  forall p, prime p -> Z.divide p x -> p <= ans.

Lemma no_factor_between_empty : forall x lo hi,
  hi <= lo ->
  ~ HasFactorBetween x lo hi.
Proof.
  intros x lo hi Hle [k [H1 [H2 _]]].
  lia.
Qed.

Lemma prime_divisor_bound_mono : forall x hi1 hi2,
  hi1 <= hi2 ->
  PrimeDivisorBound x hi1 ->
  PrimeDivisorBound x hi2.
Proof.
  intros x hi1 hi2 Hle Hbound p Hp Hdiv.
  specialize (Hbound p Hp Hdiv).
  lia.
Qed.

Lemma divide_le : forall a b,
  1 <= a ->
  0 <= b ->
  Z.divide a b ->
  a <= b.
Proof.
  intros a b Ha Hb [k Hk].
  subst b.
  assert (0 <= k) by nia.
  nia.
Qed.

Lemma prime_divisor_bound_mul_succ : forall q i,
  2 <= i ->
  PrimeDivisorBound q i ->
  PrimeDivisorBound (q * i) (i + 1).
Proof.
  intros q i Hi Hbound p Hp Hdiv.
  apply prime_mult in Hdiv; auto.
  destruct Hdiv as [Hdivq | Hdivi].
  - specialize (Hbound p Hp Hdivq).
    lia.
  - pose proof (prime_ge_2 _ Hp).
    pose proof (divide_le p i ltac:(lia) ltac:(lia) Hdivi).
    lia.
Qed.

Lemma no_factor_between_divide : forall n i q,
  2 <= i ->
  n = q * i ->
  ~ HasFactorBetween n 2 i ->
  ~ HasFactorBetween q 2 i.
Proof.
  intros n i q Hi Hn Hnone [k [Hk1 [Hk2 Hdiv]]].
  apply Hnone.
  exists k.
  repeat split; try lia.
  destruct Hdiv as [t Ht].
  exists (t * i).
  subst n q.
  nia.
Qed.
