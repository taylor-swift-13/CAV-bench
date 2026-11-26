Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
Require Export Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.

Local Open Scope Z_scope.

Definition HasFactorBetween (x lo hi : Z) : Prop :=
  exists k, lo <= k /\ k < hi /\ Z.divide k x.

Definition LargestPrimeFactor (n ans : Z) : Prop :=
  prime ans /\
  Z.divide ans n /\
  forall p, prime p -> Z.divide p n -> p <= ans.

Definition SameLargestPrimeFactor (n m : Z) : Prop :=
  forall ans, LargestPrimeFactor n ans <-> LargestPrimeFactor m ans.

Definition OuterInv (orig cur i : Z) : Prop :=
  SameLargestPrimeFactor orig cur /\
  ((i <= cur /\ ~ HasFactorBetween cur 2 i) \/
   (cur < i /\ prime cur)).

Definition InnerInv (orig cur i : Z) : Prop :=
  SameLargestPrimeFactor orig cur /\
  ~ HasFactorBetween cur 2 i.

Lemma no_factor_between_empty : forall x lo hi,
  hi <= lo ->
  ~ HasFactorBetween x lo hi.
Proof.
  unfold HasFactorBetween.
  intros x lo hi Hle [k [? [? _]]].
  lia.
Qed.

Lemma no_factor_between_snoc : forall x lo d,
  2 <= d ->
  lo <= d ->
  Z.rem x d <> 0 ->
  ~ HasFactorBetween x lo d ->
  ~ HasFactorBetween x lo (d + 1).
Proof.
  intros x lo d Hd Hlo Hmod Hnone [k [Hklo [Hkd Hdiv]]].
  destruct (Z.eq_dec k d) as [-> | Hneq].
  - destruct Hdiv as [q Hq].
    apply Hmod.
    apply Z.rem_divide.
    + lia.
    + exists q; exact Hq.
  - apply Hnone.
    exists k.
    repeat split; try lia.
    exact Hdiv.
Qed.

Lemma prime_of_no_factor_from_2 : forall x,
  2 <= x ->
  ~ HasFactorBetween x 2 x ->
  prime x.
Proof.
  intros x Hx Hnone.
  apply prime_alt.
  split; [lia |].
  intros n Hn Hdiv.
  apply Hnone.
  exists n.
  repeat split; try lia.
  exact Hdiv.
Qed.

Lemma largest_prime_factor_self : forall p,
  prime p ->
  LargestPrimeFactor p p.
Proof.
  intros p Hp.
  unfold LargestPrimeFactor.
  split; [exact Hp |].
  split.
  - exists 1. ring.
  - intros q Hq Hdiv.
    pose proof (prime_ge_2 _ Hq) as Hqge2.
    pose proof (prime_ge_2 _ Hp) as Hpge2.
    destruct Hdiv as [k Hk].
    assert (1 <= k) by nia.
    nia.
Qed.

Lemma same_largest_prime_factor_refl : forall n,
  SameLargestPrimeFactor n n.
Proof.
  intros n ans; tauto.
Qed.

Lemma factor_of_division_factor_of_original : forall n i p,
  0 < i ->
  Z.divide i n ->
  Z.divide p (n / i) ->
  Z.divide p n.
Proof.
  intros n i p Hi Hdivi Hdivp.
  destruct Hdivi as [k Hk].
  destruct Hdivp as [q Hq].
  subst n.
  exists (i * q).
  assert (Hki : k * i / i = k).
  {
    rewrite Z.div_mul; lia.
  }
  rewrite Hki in Hq.
  nia.
Qed.

Lemma factor_of_original_small_contra : forall n i p,
  2 <= i ->
  ~ HasFactorBetween n 2 i ->
  prime p ->
  p < i ->
  Z.divide p n ->
  False.
Proof.
  intros n i p Hi Hnone Hp Hlt Hdiv.
  apply Hnone.
  exists p.
  split.
  - pose proof (prime_ge_2 _ Hp). lia.
  - split; [lia | exact Hdiv].
Qed.

Lemma divisor_with_no_small_factor_is_prime : forall n i,
  2 <= i ->
  i <= n ->
  Z.rem n i = 0 ->
  ~ HasFactorBetween n 2 i ->
  prime i.
Proof.
  intros n i Hi Hin Hrem Hnone.
  apply prime_alt.
  split; [lia |].
  intros d Hd Hdivd.
  assert (Z.divide d n).
  {
    apply Z.rem_divide in Hrem; try lia.
    destruct Hrem as [k Hk].
    destruct Hdivd as [q Hq].
    exists (q * k).
    subst n.
    nia.
  }
  destruct (Z_lt_ge_dec d i) as [Hlt | Hge].
  - exfalso.
    apply Hnone.
    exists d.
    repeat split; try lia.
    exact H.
  - lia.
Qed.

Lemma inner_inv_division : forall orig n i,
  2 <= i ->
  i <= n ->
  Z.rem n i = 0 ->
  InnerInv orig n i ->
  InnerInv orig (n / i) i.
Proof.
  intros orig n i Hi Hin Hrem [Hsame Hnone].
  split.
  - intros ans.
    split; intros Hlp.
    + unfold LargestPrimeFactor in *.
      specialize (Hsame ans).
      destruct Hsame as [Horig_to_cur _].
      specialize (Horig_to_cur Hlp).
      destruct Horig_to_cur as [Hans [Hdiv Hall]].
      split; [exact Hans |].
      split.
      * destruct Hdiv as [k Hk].
        assert (Hdivn : Z.divide ans n).
        { exists k. exact Hk. }
        apply Z.rem_divide in Hrem; try lia.
        destruct Hrem as [q Hq].
        subst n.
        destruct (prime_mult ans Hans q i Hdivn) as [Hpi | Hpk].
        -- subst ans.
           exists (n / i / i).
           nia.
        -- exists k.
           nia.
      * intros p Hp Hpdiv.
        apply Hall; try exact Hp.
        apply factor_of_division_factor_of_original with (i := i); auto.
        apply Z.rem_divide; lia.
    + unfold LargestPrimeFactor in *.
      specialize (Hsame ans).
      destruct Hsame as [_ Hcur_to_orig].
      apply Hcur_to_orig.
      destruct Hlp as [Hans [Hdiv Hall]].
      split; [exact Hans |].
      split.
      * apply factor_of_division_factor_of_original with (i := i); auto.
        apply Z.rem_divide; lia.
      * intros p Hp Hpdiv.
        apply Z.rem_divide in Hrem; try lia.
        destruct Hrem as [q Hq].
        subst n.
        pose proof (divisor_with_no_small_factor_is_prime n i Hi Hin Hrem Hnone) as Hpi.
        destruct (prime_mult p Hp q i Hpdiv) as [Hdivni | Hpeq].
        -- apply Hall; auto.
        -- subst p.
           assert (i <= ans).
           {
             apply Hall; try exact Hpi.
             exists 1.
             nia.
           }
           exact H.
  - intros [p [Hlo [Hlt Hdiv]]].
    apply Hnone.
    exists p.
    repeat split; try lia.
    apply factor_of_division_factor_of_original with (i := i); auto.
    apply Z.rem_divide; lia.
Qed.

Lemma outer_inv_init : forall n,
  2 <= n ->
  OuterInv n n 2.
Proof.
  intros n Hn.
  split.
  - apply same_largest_prime_factor_refl.
  - left.
    split; [lia |].
    apply no_factor_between_empty.
    lia.
Qed.

Lemma outer_inv_to_inner_inv : forall orig n i,
  2 <= i ->
  2 <= n ->
  i <= n / i ->
  OuterInv orig n i ->
  i <= n /\ InnerInv orig n i.
Proof.
  intros orig n i Hi Hn Hguard [Hsame [[Hin Hnone] | [Hlt Hprime]]].
  - split; [exact Hin |].
    split; assumption.
  - exfalso.
    assert (n < i * i) by nia.
    pose proof (prime_of_no_factor_before_square n i Hn Hi H Hnone) as Hprime_n.
    pose proof (prime_ge_2 _ Hprime) as Hprime_ge_2.
    nia.
Qed.

Lemma inner_inv_to_outer_inv_notdiv : forall orig n i,
  2 <= i ->
  InnerInv orig n i ->
  Z.rem n i <> 0 ->
  OuterInv orig n (i + 1).
Proof.
  intros orig n i Hi [Hsame Hnone] Hmod.
  split.
  - exact Hsame.
  - left.
    split.
    + lia.
    + apply no_factor_between_snoc; try lia; auto.
Qed.

Lemma inner_inv_to_outer_inv_eq : forall orig n i,
  2 <= i ->
  i <= n ->
  InnerInv orig n i ->
  n <= i ->
  Z.rem n i = 0 ->
  OuterInv orig n (i + 1).
Proof.
  intros orig n i Hi Hin [Hsame Hnone] Hni Hrem.
  assert (n = i) by lia.
  subst n.
  split.
  - exact Hsame.
  - right.
    split; [lia |].
    apply divisor_with_no_small_factor_is_prime with (n := i); try lia.
Qed.

Lemma outer_inv_finish : forall orig n i,
  2 <= i ->
  2 <= n ->
  i > n / i ->
  OuterInv orig n i ->
  LargestPrimeFactor orig n.
Proof.
  intros orig n i Hi Hn Hexit [Hsame [[Hin Hnone] | [Hlt Hprime]]].
  - assert (n < i * i) by nia.
    pose proof (prime_of_no_factor_before_square n i Hn Hi H Hnone) as Hprime_n.
    destruct Hsame as [_ Hbackward].
    apply Hbackward.
    apply largest_prime_factor_self.
    exact Hprime_n.
  - destruct Hsame as [_ Hbackward].
    apply Hbackward.
    apply largest_prime_factor_self.
    exact Hprime.
Qed.
