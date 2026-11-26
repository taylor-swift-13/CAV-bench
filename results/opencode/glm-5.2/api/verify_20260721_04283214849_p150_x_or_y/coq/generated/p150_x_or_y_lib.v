Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
Local Open Scope Z_scope.

(* No divisor of n lies in the half-open range [2, hi). *)
Definition NoDivisorBelow (n hi : Z) : Prop :=
  forall d, 2 <= d -> d < hi -> ~ (Z.divide d n).

(* n admits a proper divisor d with 2 <= d < n. *)
Definition HasProperDivisor (n : Z) : Prop :=
  exists d, 2 <= d /\ d < n /\ Z.divide d n.

(* The flag isp correctly reflects whether a proper divisor has been
   discovered while scanning divisors below i:
     isp = 1  with  no divisor of n in [2, i)
     isp = 0  with  a proper divisor of n already found. *)
Definition IspState (n isp i : Z) : Prop :=
  (isp = 1 /\ NoDivisorBelow n i) \/ (isp = 0 /\ HasProperDivisor n).

(* i <= n / i  together with  0 <= n  and  0 < i  implies  i * i <= n. *)
Lemma div_le_self_mul : forall n i,
  0 <= n -> 0 < i -> i <= Z.quot n i -> i * i <= n.
Proof.
  intros n i Hn Hi Hle.
  assert (Hineq : i <> 0) by lia.
  pose proof (Z.quot_rem n i Hineq) as Hd.
  pose proof (Z.rem_bound_pos n i Hn Hi) as Hmb.
  destruct Hmb as [Hmb1 Hmb2].
  nia.
Qed.

(* i <= n / i  with  2 <= i  and  2 <= n  implies  i < n. *)
Lemma div_guard_lt : forall n i,
  2 <= n -> 2 <= i -> i <= Z.quot n i -> i < n.
Proof.
  intros n i Hn Hi Hle.
  assert (Hn0 : 0 <= n) by lia.
  assert (Hi0 : 0 < i) by lia.
  pose proof (div_le_self_mul n i Hn0 Hi0 Hle) as Hmul.
  nia.
Qed.

(* n mod i = 0  (with i <> 0)  implies  Z.divide i n. *)
Lemma mod_zero_divide : forall n i,
  i <> 0 -> Z.rem n i = 0 -> Z.divide i n.
Proof.
  intros n i Hi Hmod.
  exists (Z.quot n i).
  pose proof (Z.quot_rem n i Hi) as Hd.
  lia.
Qed.

(* Z.divide i n  (with 0 <= n, 0 < i)  implies  n mod i = 0. *)
Lemma divide_mod_zero : forall n i,
  0 <= n -> Z.divide i n -> 0 < i -> Z.rem n i = 0.
Proof.
  intros n i Hn [q Hq] Hi.
  assert (Hineq : i <> 0) by lia.
  rewrite Hq.
  pose proof (Z.quot_rem (q * i) i Hineq) as Hd.
  pose proof (Z.quot_mul q i Hineq) as Hdm.
  lia.
Qed.

(* If n has a proper divisor d with 2 <= d < n, then n is not prime. *)
Lemma proper_divisor_not_prime : forall n d,
  2 <= d -> d < n -> Z.divide d n -> ~ prime n.
Proof.
  intros n d Hd Hlt Hdiv Hprime.
  destruct Hprime as [_ Hprime'].
  assert (Hb : 1 <= d < n) by (split; lia).
  pose proof (Hprime' d Hb) as Hrp.
  pose proof (Z.gcd_greatest d n d (Z.divide_refl d) Hdiv) as Hgg.
  unfold rel_prime in Hrp.
  destruct Hrp as [H1 H2 H3].
  assert (H01 : 0 <= 1) by lia.
  assert (Hgcdn : Z.gcd d n = 1).
  { apply (Z.gcd_unique d n 1 H01 H1 H2 H3). }
  rewrite Hgcdn in Hgg.
  destruct Hgg as [k Hk].
  assert (Habs : Z.abs k * Z.abs d = 1).
  { rewrite <- Z.abs_mul. rewrite <- Hk. reflexivity. }
  assert (Hda : 2 <= Z.abs d) by lia.
  assert (Hka : 0 <= Z.abs k) by apply Z.abs_nonneg.
  destruct (Z.eq_dec (Z.abs k) 0) as [Hk0 | Hkne0].
  - rewrite Hk0 in Habs. simpl in Habs. lia.
  - exfalso.
    assert (Hk1 : 1 <= Z.abs k) by lia.
    assert (2 <= Z.abs k * Z.abs d) by nia.
    lia.
Qed.

(* Helper: if no sqrt-divisor of n exists and d | n with 2 <= d < n,
   then False (via the quotient argument when d*d > n). *)
Lemma no_sqrt_divisor_all : forall n d,
  2 <= n ->
  (forall e, 2 <= e -> e * e <= n -> ~ Z.divide e n) ->
  2 <= d -> d < n -> Z.divide d n -> False.
Proof.
  intros n d Hn Hnd Hd Hlt Hdiv.
  destruct (Z.le_gt_cases (d * d) n) as [Hle | Hgt].
  - exfalso. apply (Hnd d Hd Hle Hdiv).
  - destruct Hdiv as [q Hq].
    assert (Hqpos : 0 < q).
    { destruct (Z.le_gt_cases 0 q) as [Hge | Hqlt0].
      - destruct (Z.eq_dec q 0) as [Heq | Hne].
        + exfalso. subst q. simpl in Hq. lia.
        + lia.
      - exfalso. assert (Hneg : q * d < 0) by nia. rewrite <- Hq in Hneg. lia. }
    assert (Hq2 : 2 <= q).
    { destruct (Z.eq_dec q 1) as [Heq | Hne].
      - exfalso. subst q. rewrite Z.mul_1_l in Hq. lia.
      - lia. }
    assert (Hdpos : 0 < d) by lia.
    assert (Hqlt : q < d).
    { destruct (Z.mul_lt_mono_pos_r d q d Hdpos) as [_ H2].
      apply H2. rewrite <- Hq. exact Hgt. }
    assert (Hqq : q * q <= n) by nia.
    assert (Hqdiv : Z.divide q n).
    { exists d. rewrite Hq. lia. }
    apply (Hnd q Hq2 Hqq Hqdiv).
Qed.

(* If 2 <= n and no d with 2 <= d and d*d <= n divides n, then n is prime. *)
Lemma no_divisor_sqrt_prime : forall n,
  2 <= n ->
  (forall d, 2 <= d -> d * d <= n -> ~ Z.divide d n) ->
  prime n.
Proof.
  intros n Hn Hnd.
  split.
  - lia.
  - intros k Hk. unfold rel_prime.
    constructor.
    + exists k. lia.
    + exists n. lia.
    + intros x Hxk Hxn.
      pose proof (Z.abs_nonneg x) as Hxabs.
      assert (Hcase : Z.abs x <= 1 \/ 1 < Z.abs x) by lia.
      destruct Hcase as [Hle | Hgt].
      * (* |x| <= 1 *)
        assert (Hxsq : 0 <= x * x) by nia.
        assert (Hax : Z.abs (x * x) = x * x) by (apply Z.abs_eq; exact Hxsq).
        rewrite Z.abs_mul in Hax.
        destruct (Z.eq_dec (Z.abs x) 0) as [Hx0 | Hxne0].
        -- (* |x| = 0, x = 0, 0 | k means k = 0, but k >= 1 *)
           exfalso.
           assert (Hxeq0 : x = 0).
           { destruct x as [|p|p]; simpl in Hx0; try reflexivity; try discriminate. }
           rewrite Hxeq0 in Hxk. destruct Hxk as [q0 Hq0]. rewrite Z.mul_0_r in Hq0. lia.
        -- (* |x| = 1, x * x = 1, so x | 1 *)
           assert (Hax1 : Z.abs x = 1) by lia.
           rewrite Hax1 in Hax. exists x. lia.
      * (* |x| >= 2: use no_sqrt_divisor_all *)
        assert (Hd2 : 2 <= Z.abs x) by lia.
        assert (Hdxn : Z.divide (Z.abs x) n) by (apply (proj2 (Z.divide_abs_l x n) Hxn)).
        assert (Hdxk : Z.divide (Z.abs x) k) by (apply (proj2 (Z.divide_abs_l x k) Hxk)).
        destruct Hdxk as [s Hs].
        assert (Hspos : 0 < s).
        { assert (Hscase : 0 <= s \/ s < 0) by lia.
          destruct Hscase as [Hge | Hslt0].
          - destruct (Z.eq_dec s 0) as [Heq | Hne].
            + exfalso. subst s. rewrite Z.mul_0_l in Hs. lia.
            + lia.
          - exfalso. assert (Hneg : s * (Z.abs x) < 0) by nia. rewrite <- Hs in Hneg. lia. }
        assert (Hdlt : Z.abs x < n) by nia.
        exfalso. apply (no_sqrt_divisor_all n (Z.abs x) Hn Hnd Hd2 Hdlt Hdxn).
Qed.

(* i > n / i  with  0 <= n  and  0 < i  implies  i * i > n. *)
Lemma quot_gt_implies_mul_gt : forall n i,
  0 <= n -> 0 < i -> i > Z.quot n i -> i * i > n.
Proof.
  intros n i Hn Hi Hgt.
  assert (Hineq : i <> 0) by lia.
  pose proof (Z.quot_rem n i Hineq) as Hd.
  pose proof (Z.rem_bound_pos n i Hn Hi) as Hmb.
  destruct Hmb as [Hmb1 Hmb2].
  nia.
Qed.

(* Loop-step helper: when n mod i = 0 and the guard i <= n/i holds,
   a proper divisor of n exists (new flag 0 is justified). *)
Lemma isp_step_found : forall n isp i,
  IspState n isp i ->
  2 <= n -> 2 <= i ->
  Z.rem n i = 0 -> i <= Z.quot n i ->
  HasProperDivisor n.
Proof.
  intros n isp i Hst Hn Hi Hmod Hguard.
  unfold IspState in Hst.
  destruct Hst as [[Hisp Hnd] | [Hisp Hhd]].
  - exists i.
    assert (Hlt : i < n) by (apply div_guard_lt; lia).
    assert (Hineq : i <> 0) by lia.
    repeat split; [lia | exact Hlt | apply (mod_zero_divide n i Hineq Hmod)].
  - exact Hhd.
Qed.

(* Loop-step helper: when n mod i <> 0, the invariant is preserved
   from upper bound i to i+1 (isp unchanged). *)
Lemma isp_step_skip : forall n isp i,
  IspState n isp i ->
  2 <= n -> 2 <= i -> Z.rem n i <> 0 ->
  IspState n isp (i + 1).
Proof.
  intros n isp i Hst Hn Hi Hmod.
  unfold IspState in *.
  destruct Hst as [[Hisp Hnd] | [Hisp Hhd]].
  - left. split; [exact Hisp |].
    intros d Hd2 Hdl.
    assert (Hcase : d < i \/ d = i) by lia.
    destruct Hcase as [Hlt | Heq].
    + apply Hnd; lia.
    + subst d.
      intro Hdiv.
      assert (Hn0 : 0 <= n) by lia.
      assert (Hi0 : 0 < i) by lia.
      pose proof (divide_mod_zero n i Hn0 Hdiv Hi0) as Hm0.
      congruence.
  - right. split; [exact Hisp | exact Hhd].
Qed.
