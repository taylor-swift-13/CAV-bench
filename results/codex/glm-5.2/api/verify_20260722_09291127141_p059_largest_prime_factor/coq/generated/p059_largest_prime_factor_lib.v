Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
Local Open Scope Z_scope.

Lemma prime_divisor_exists :
  forall m, 2 <= m -> exists p, prime p /\ Z.divide p m.
Proof.
  intros m Hm.
  assert (Hsearch :
    forall d, 2 <= d -> d <= m ->
    (forall d', 2 <= d' -> d' < d -> ~ Z.divide d' m) ->
    exists k, 2 <= k /\ k <= m /\ Z.divide k m /\
    (forall d', 2 <= d' -> d' < k -> ~ Z.divide d' m)).
  { intros d. pattern d. apply (well_founded_induction (Z.gt_wf m)).
    clear d. intros d IH dge2 dlem Hnodiv.
    destruct (Zdivide_dec d m) as [Hdvd | Hndvd].
    - exists d. split; [lia | split; [lia | split; [exact Hdvd | intros d' Hd'2 Hd'lt; apply Hnodiv; lia]]].
    - destruct (Z_lt_le_dec d m) as [Hdlt | Hdeq].
      + destruct (IH (d + 1)) as [k [Hk2 [Hklem [Hkvd Hkmin]]]].
        * split; [lia | lia].
        * lia.
        * lia.
        * intros d' Hd'2 Hd'lt.
          destruct (Z_lt_le_dec d' d) as [Hd'ltd | Hd'ged].
          -- apply Hnodiv; lia.
          -- assert (d' = d) by lia. subst. exact Hndvd.
        * exists k. split; [lia | split; [lia | split; [exact Hkvd | exact Hkmin]]].
      + exfalso. assert (d = m) by lia. subst. apply Hndvd. apply Z.divide_refl. }
  assert (Hempty : forall d', 2 <= d' -> d' < 2 -> ~ Z.divide d' m) by (intros d' H1 H2 _; lia).
  destruct (Hsearch 2 ltac:(lia) Hm Hempty) as [d [Hd2 [Hdlem [Hdvd Hdmin]]]].
  exists d. split.
  { apply prime_intro. lia.
    intros n Hn.
    destruct (Z.eq_dec (Z.gcd n d) 1) as [Hgcd1 | Hgcdne1].
    - apply Zgcd_1_rel_prime. exact Hgcd1.
    - exfalso.
      assert (Hgcdnn : 0 <= Z.gcd n d) by apply Z.gcd_nonneg.
      assert (Hgcdne0 : Z.gcd n d <> 0).
      { intro H. apply Z.gcd_eq_0 in H. lia. }
      assert (Hgcdge2 : 2 <= Z.gcd n d) by lia.
      pose proof (Z.gcd_divide_r n d) as Hgcdd.
      pose proof (Z.gcd_divide_l n d) as Hgcdn.
      pose proof (Z.divide_trans (Z.gcd n d) d m Hgcdd Hdvd) as Hgcdm.
      assert (Hgcdle : Z.gcd n d <= n) by (apply Z.divide_pos_le; [lia | exact Hgcdn]).
      assert (Hgcdlt : Z.gcd n d < d) by lia.
      apply (Hdmin (Z.gcd n d) Hgcdge2 Hgcdlt).
      exact Hgcdm. }
  exact Hdvd.
Qed.

Lemma i_sq_gt_n : forall n i, i >= 2 -> n >= 0 -> i > Z.div n i -> i * i > n.
Proof.
  intros n i Hige2 Hnneg Higtdiv.
  assert (Hinz : i <> 0) by lia.
  assert (Hipos : 0 < i) by lia.
  pose proof (Z.div_mod n i Hinz) as Hdm.
  pose proof (Z.mod_pos_bound n i Hipos) as Hmb.
  nia.
Qed.

Lemma div_ge_i_from_inv :
  forall n i,
    i >= 2 -> n > i -> n mod i = 0 ->
    (forall p, prime p -> 2 <= p -> p < i -> ~ Z.divide p n \/ n = p) ->
    i <= Z.div n i.
Proof.
  intros n i Hige2 Hngti Hnmodi Hnofac.
  assert (Hinz : i <> 0) by lia.
  pose proof (proj2 (Z.div_exact n i Hinz)) as Hdivex.
  apply Hdivex in Hnmodi.
  assert (Hmge2 : 2 <= Z.div n i) by nia.
  assert (Hmdivn : Z.divide (Z.div n i) n) by (exists i; nia).
  destruct (Z_lt_le_dec (Z.div n i) i) as [Hmlti | Hmgei].
  - exfalso.
    destruct (prime_divisor_exists (Z.div n i) Hmge2) as [p [Hp Hpdivm]].
    pose proof (prime_ge_2 p Hp) as Hpge2.
    pose proof (Z.divide_trans p (Z.div n i) n Hpdivm Hmdivn) as Hpdivn.
    assert (Hplem : p <= Z.div n i) by (apply Z.divide_pos_le; [lia | exact Hpdivm]).
    assert (Hplti : p < i) by lia.
    destruct (Hnofac p Hp Hpge2 Hplti) as [Hndivpn | Hneqp].
    + exfalso. exact (Hndivpn Hpdivn).
    + lia.
  - exact Hmgei.
Qed.

Lemma prime_from_inv :
  forall n i,
    2 <= n -> i >= 2 ->
    (forall p, prime p -> 2 <= p -> p < i -> ~ Z.divide p n \/ n = p) ->
    i > Z.div n i -> prime n.
Proof.
  intros n i Hn2 Hige2 Hnofac Higtdiv.
  pose proof (i_sq_gt_n n i Hige2 ltac:(lia) Higtdiv) as Hi2gt.
  destruct (prime_divisor_exists n Hn2) as [p [Hp Hpdivn]].
  pose proof (prime_ge_2 p Hp) as Hpge2.
  destruct (Z_lt_le_dec p i) as [Hplti | Hpgei].
  - destruct (Hnofac p Hp Hpge2 Hplti) as [Hndivpn | Hneqp].
    + exfalso. exact (Hndivpn Hpdivn).
    + subst. exact Hp.
  - assert (Hpinz : p <> 0) by lia.
    pose proof (proj2 (Z.mod_divide n p Hpinz)) as Hmoddiv.
    apply Hmoddiv in Hpdivn.
    pose proof (proj2 (Z.div_exact n p Hpinz)) as Hdivex.
    apply Hdivex in Hpdivn.
    assert (Hkdivn : Z.divide (Z.div n p) n) by (exists p; nia).
    assert (Hklediv : Z.div n p <= Z.div n i) by (apply Z.div_le_compat_l; lia).
    assert (Hklti : Z.div n p < i) by lia.
    destruct (Z_lt_le_dec 1 (Z.div n p)) as [Hkgt1 | Hkeq1].
    + destruct (prime_divisor_exists (Z.div n p) ltac:(lia)) as [q [Hq Hqdivk]].
      pose proof (Z.divide_trans q (Z.div n p) n Hqdivk Hkdivn) as Hqdivn.
      pose proof (prime_ge_2 q Hq) as Hqge2.
      assert (Hqlek : q <= Z.div n p) by (apply Z.divide_pos_le; [lia | exact Hqdivk]).
      assert (Hqlti : q < i) by lia.
      destruct (Hnofac q Hq Hqge2 Hqlti) as [Hndivqn | Hneqq].
      * exfalso. exact (Hndivqn Hqdivn).
      * subst. exact Hq.
    + assert (Hkge1 : Z.div n p >= 1) by nia.
      assert (Hkeq : Z.div n p = 1) by lia.
      assert (n = p) by nia.
      subst. exact Hp.
Qed.
