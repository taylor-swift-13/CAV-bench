Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
Require Export Coq.ZArith.Znumtheory.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.

Import ListNotations.
Local Open Scope Z_scope.

Definition zprod (fs : list Z) : Z :=
  fold_right Z.mul 1 fs.

Definition HasFactorBetween (x lo hi : Z) : Prop :=
  exists k, lo <= k /\ k < hi /\ Z.divide k x.

Definition ExtractedPrimeFactors (x a num : Z) : Prop :=
  exists fs,
    Forall prime fs /\
    Zlength fs = num /\
    x = zprod fs * a.

Definition multiply_prime (x : Z) : Prop :=
  exists p q r,
    prime p /\ prime q /\ prime r /\
    x = p * q * r.

Lemma zprod_app : forall xs ys,
  zprod (xs ++ ys) = zprod xs * zprod ys.
Proof.
  intros xs ys.
  induction xs as [| x xs IH].
  - reflexivity.
  - simpl. rewrite IH. lia.
Qed.

Lemma zprod_pos : forall fs,
  Forall prime fs ->
  1 <= zprod fs.
Proof.
  intros fs Hfs.
  induction Hfs.
  - simpl. lia.
  - simpl.
    pose proof (prime_ge_2 x H) as Hx.
    nia.
Qed.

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
  x mod d <> 0 ->
  ~ HasFactorBetween x lo d ->
  ~ HasFactorBetween x lo (d + 1).
Proof.
  intros x lo d Hd Hlo Hmod Hnone [k [Hklo [Hkd Hdiv]]].
  destruct (Z.eq_dec k d) as [-> | Hneq].
  - destruct Hdiv as [q Hq].
    apply Hmod.
    apply Z.rem_divide; lia.
  - apply Hnone.
    exists k.
    repeat split; try lia.
    exact Hdiv.
Qed.

Lemma prime_of_no_factor_before_square : forall x d,
  2 <= x ->
  2 <= d ->
  x < d * d ->
  ~ HasFactorBetween x 2 d ->
  prime x.
Proof.
  intros x d Hx Hd Hsquare Hnone.
  apply prime_alt.
  split; [lia |].
  intros n Hn Hdiv.
  destruct (Z_lt_ge_dec n d) as [Hnd | Hdn].
  - apply Hnone.
    exists n.
    repeat split; try lia.
    exact Hdiv.
  - destruct Hdiv as [q Hq].
    assert (0 < q).
    {
      destruct (Z_le_gt_dec q 0) as [Hqle | Hqgt]; [| lia].
      assert (q * n <= 0) by nia.
      lia.
    }
    assert (q <> 1) by nia.
    assert (2 <= q) by lia.
    assert (q < d).
    {
      destruct (Z_lt_ge_dec q d) as [Hqd | Hdq]; [lia |].
      assert (d * d <= q * n) by nia.
      lia.
    }
    apply Hnone.
    exists q.
    repeat split; try lia.
    exists n.
    lia.
Qed.

Lemma prime_divisor_lt_self : forall n p,
  2 <= n ->
  prime p ->
  Z.divide p n ->
  p < n ->
  HasFactorBetween n 2 n.
Proof.
  intros n p Hn Hp Hdiv Hlt.
  exists p.
  repeat split; try lia.
  exact Hdiv.
Qed.

Lemma divide_no_factor_prime : forall x d,
  2 <= d ->
  d <= x ->
  Z.divide d x ->
  ~ HasFactorBetween x 2 d ->
  prime d.
Proof.
  intros x d Hd Hdx Hdiv Hnone.
  destruct (prime_dec d) as [Hp | Hnp]; auto.
  exfalso.
  assert (1 < d) by lia.
  pose proof (prime_divisor d H) as [p [Hp Hpd]].
  assert (p < d).
  {
    destruct (Z.eq_dec p d) as [Heq | Hneq].
    - subst. contradiction.
    - pose proof (prime_ge_2 _ Hp). lia.
  }
  apply Hnone.
  exists p.
  repeat split; try lia.
  destruct Hpd as [k Hk].
  destruct Hdiv as [q Hq].
  exists (k * q).
  nia.
Qed.

Lemma extracted_prime_factors_init : forall x,
  ExtractedPrimeFactors x x 0.
Proof.
  intros x.
  exists [].
  split; [constructor |].
  split; simpl; lia.
Qed.

Lemma extracted_prime_factors_step : forall x a num d a',
  ExtractedPrimeFactors x a num ->
  prime d ->
  a = d * a' ->
  ExtractedPrimeFactors x a' (num + 1).
Proof.
  intros x a num d a' [fs [Hfs [Hlen Hx]]] Hd Ha.
  exists (fs ++ [d]).
  split.
  - apply Forall_app. split; auto. constructor; auto. constructor.
  - split.
    + rewrite Zlength_app. simpl. lia.
    + rewrite zprod_app. simpl. rewrite Hx, Ha. lia.
Qed.

Lemma multiply_prime_of_state_two : forall x a,
  prime a ->
  ExtractedPrimeFactors x a 2 ->
  multiply_prime x.
Proof.
  intros x a Ha [fs [Hfs [Hlen Hx]]].
  destruct fs as [| p [| q fs]]; simpl in Hlen.
  - lia.
  - lia.
  - destruct fs as [| r fs].
    + inversion Hfs as [| ? ? Hp Hrest].
      inversion Hrest as [| ? ? Hq _].
      exists p, q, a.
      repeat split; auto.
      simpl in Hx.
      lia.
    + simpl in Hlen. lia.
Qed.

Lemma prime_product_single : forall fs p,
  Forall prime fs ->
  zprod fs = p ->
  prime p ->
  Zlength fs = 1.
Proof.
  intros fs p Hfs.
  induction Hfs as [| x xs Hx Hxs IH]; intros Heq Hp.
  - simpl in Heq. pose proof (prime_ge_2 _ Hp). lia.
  - destruct xs as [| y ys].
    + simpl. lia.
    + simpl in Heq.
      pose proof (prime_ge_2 _ Hx).
      assert (1 < zprod (y :: ys)).
      {
        simpl.
        inversion Hxs; subst.
        pose proof (prime_ge_2 _ H1).
        nia.
      }
      pose proof (prime_ge_2 _ Hp).
      nia.
Qed.

Lemma prime_product_pair : forall fs p q,
  Forall prime fs ->
  zprod fs = p * q ->
  prime p ->
  prime q ->
  Zlength fs = 2.
Proof.
  intros fs p q Hfs Heq Hp Hq.
  destruct fs as [| x xs].
  - simpl in Heq. pose proof (prime_ge_2 _ Hp). pose proof (prime_ge_2 _ Hq). nia.
  - inversion Hfs as [| ? ? Hx Hxs]; subst.
    assert (Z.divide x (p * q)).
    {
      exists (zprod xs).
      simpl in Heq. nia.
    }
    apply prime_mult in H as [Hxp | Hxq]; try exact Hx.
    + pose proof (prime_div_prime _ _ Hxp Hx Hp) as ->.
      assert (zprod xs = q).
      {
        simpl in Heq.
        pose proof (prime_ge_2 _ Hp).
        nia.
      }
      simpl.
      rewrite (prime_product_single xs q Hxs H Hq).
      lia.
    + pose proof (prime_div_prime _ _ Hxq Hx Hq) as ->.
      assert (zprod xs = p).
      {
        simpl in Heq.
        pose proof (prime_ge_2 _ Hq).
        nia.
      }
      simpl.
      rewrite (prime_product_single xs p Hxs H Hp).
      lia.
Qed.

Lemma multiply_prime_state_count_two : forall x a num,
  multiply_prime x ->
  prime a ->
  ExtractedPrimeFactors x a num ->
  num = 2.
Proof.
  intros x a num [p [q [r [Hp [Hq [Hr Hx]]]]]] Ha [fs [Hfs [Hlen Hstate]]].
  assert (Z.divide a (p * q * r)).
  {
    exists (zprod fs).
    rewrite <- Hx, Hstate.
    nia.
  }
  assert (a = p \/ a = q \/ a = r).
  {
    apply prime_mult in H; try exact Ha.
    - destruct H as [Hap | Hqr].
      + left. apply prime_div_prime with (p := a); auto.
      + apply prime_mult in Hqr; try exact Ha.
        destruct Hqr as [Haq | Har].
        * right. left. apply prime_div_prime with (p := a); auto.
        * right. right. apply prime_div_prime with (p := a); auto.
    - apply prime_mult; assumption.
  }
  destruct H as [-> | [-> | ->]].
  - assert (zprod fs = q * r) by (rewrite Hstate in Hx; nia).
    rewrite Hlen.
    apply prime_product_pair with (p := q) (q := r); auto.
  - assert (zprod fs = p * r) by (rewrite Hstate in Hx; nia).
    rewrite Hlen.
    apply prime_product_pair with (p := p) (q := r); auto.
  - assert (zprod fs = p * q) by (rewrite Hstate in Hx; nia).
    rewrite Hlen.
    apply prime_product_pair with (p := p) (q := q); auto.
Qed.

Lemma not_multiply_prime_lt_2 : forall x,
  x < 2 ->
  ~ multiply_prime x.
Proof.
  intros x Hlt [p [q [r [Hp [Hq [Hr Hx]]]]]].
  pose proof (prime_ge_2 _ Hp).
  pose proof (prime_ge_2 _ Hq).
  pose proof (prime_ge_2 _ Hr).
  nia.
Qed.
