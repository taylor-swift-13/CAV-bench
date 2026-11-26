Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
Require Import p150_x_or_y.

Local Open Scope Z_scope.

Definition no_divisor_below (n i : Z) : Prop :=
  forall d, 2 <= d < i -> ~ (d | n).

Definition has_small_divisor (n i : Z) : Prop :=
  exists d, 2 <= d < i /\ (d | n) /\ d * d <= n.

Lemma mod_not_zero_not_divide :
  forall n i, i > 0 -> n mod i <> 0 -> ~ (i | n).
Proof.
  intros n i Hi Hmod Hdiv.
  apply Hmod. apply Zdivide_mod. exact Hdiv.
Qed.

Lemma mod_zero_divide :
  forall n i, i > 0 -> n mod i = 0 -> (i | n).
Proof.
  intros n i Hi Hmod.
  exists (Z.div n i).
  assert (Hdm : n = i * Z.div n i + n mod i) by (apply Z.div_mod; lia).
  rewrite Hmod in Hdm. nia.
Qed.

Lemma le_div_imp_sq_le :
  forall n i, i > 0 -> n >= 0 -> i <= Z.div n i -> i * i <= n.
Proof.
  intros n i Hi Hn Hle.
  assert (Hmod : n = i * (Z.div n i) + n mod i) by (apply Z.div_mod; lia).
  assert (Hmod_bound : 0 <= n mod i) by (apply Z.mod_pos_bound; lia).
  rewrite Hmod.
  nia.
Qed.

Lemma gt_div_imp_sq_gt :
  forall n i, i > 0 -> n >= 0 -> i > Z.div n i -> i * i > n.
Proof.
  intros n i Hi Hn Hgt.
  assert (Hmod : n = i * (Z.div n i) + n mod i) by (apply Z.div_mod; lia).
  assert (Hmod_bound : 0 <= n mod i < i) by (apply Z.mod_pos_bound; lia).
  rewrite Hmod.
  nia.
Qed.

Lemma sq_le_imp_lt :
  forall n d, d >= 2 -> d * d <= n -> d < n.
Proof.
  intros n d Hd Hsq.
  assert (d * d > d) by nia.
  lia.
Qed.

Lemma divides_not_prime :
  forall n d, 2 <= d -> d < n -> (d | n) -> ~ prime n.
Proof.
  intros n d Hd Hlt Hdiv.
  intro Hprime.
  destruct Hprime as [Hgt Hrel].
  assert (Hrel_d : rel_prime d n) by (apply Hrel; split; lia).
  apply Zgcd_1_rel_prime in Hrel_d.
  assert (Hd_gcd : (d | Z.gcd d n)).
  { apply Z.gcd_greatest; [apply Z.divide_refl | exact Hdiv]. }
  rewrite Hrel_d in Hd_gcd.
  assert (Hd_le_1 : d <= 1).
  { apply Z.divide_pos_le; [lia | exact Hd_gcd]. }
  lia.
Qed.

Lemma no_divisor_below_prime :
  forall n i, 2 <= n -> 0 < i -> i * i > n -> no_divisor_below n i -> prime n.
Proof.
  intros n i Hn Hi Hsq Hnd.
  apply prime_intro.
  - lia.
  - intros m [Hm1 Hmlt].
    destruct (Z.eq_dec m 1) as [Hmeq1 | Hmne1].
    + subst m. apply rel_prime_1.
    + assert (Hm2 : 2 <= m) by lia.
      apply Zgcd_1_rel_prime.
      destruct (Z.eq_dec (Z.gcd m n) 1) as [Hgeq1 | Hgne1].
      * exact Hgeq1.
      * assert (Hg_nonneg : 0 <= Z.gcd m n) by apply Z.gcd_nonneg.
        assert (Hgdiv_m : (Z.gcd m n | m)) by apply Z.gcd_divide_l.
        assert (Hgdiv_n : (Z.gcd m n | n)) by apply Z.gcd_divide_r.
        assert (Hg_neq_0 : Z.gcd m n <> 0).
        { intro Hg0. rewrite Hg0 in Hgdiv_m.
          apply Z.divide_0_l in Hgdiv_m. lia. }
        assert (Hg_pos : 0 < Z.gcd m n) by lia.
        assert (Hg_ge2 : 2 <= Z.gcd m n) by lia.
        destruct (Z.lt_ge_cases (Z.gcd m n) i) as [Hglt | Hgge].
        -- exfalso. exact (Hnd (Z.gcd m n) (conj Hg_ge2 Hglt) Hgdiv_n).
        -- assert (Hg_le_m : Z.gcd m n <= m) by (apply Z.divide_pos_le; [lia | exact Hgdiv_m]).
           assert (Hg_lt_n : Z.gcd m n < n) by lia.
           destruct Hgdiv_n as [z Hz].
           assert (Hz_pos : 1 <= z).
           { destruct (Z.lt_trichotomy z 0) as [Hzneg | [Hzeq0 | Hzpos]].
             - nia.
             - rewrite Hzeq0 in Hz. nia.
             - lia. }
           assert (Hz_lt_i : z < i).
           { assert (Hzi_le_n : z * i <= n).
             { rewrite Hz. apply Z.mul_le_mono_pos_l; [lia | exact Hgge]. }
             nia. }
           destruct (Z.eq_dec z 1) as [Hzeq1 | Hzne1].
           ** rewrite Hzeq1 in Hz. nia.
           ** assert (Hz_ge2 : 2 <= z) by lia.
             assert (Hz_div_n : (z | n)).
             { exists (Z.gcd m n). rewrite (Z.mul_comm (Z.gcd m n) z). exact Hz. }
             exfalso. exact (Hnd z (conj Hz_ge2 Hz_lt_i) Hz_div_n).
Qed.

Lemma has_small_divisor_not_prime :
  forall n i, 2 <= n -> has_small_divisor n i -> ~ prime n.
Proof.
  intros n i Hn [d [[Hd2 Hdlt] [Hddiv Hdsq]]].
  assert (Hd_lt_n : d < n).
  { assert (d * d > d) by nia. lia. }
  apply (divides_not_prime n d); [exact Hd2 | exact Hd_lt_n | exact Hddiv].
Qed.

Lemma quot_div_eq : forall n i, 0 <= n -> 0 < i -> Z.quot n i = Z.div n i.
Proof. intros. apply Z.quot_div_nonneg; assumption. Qed.

Lemma rem_mod_eq : forall n i, 0 <= n -> 0 < i -> Z.rem n i = Z.modulo n i.
Proof.
  intros n i Hn Hi.
  assert (Hqd : Z.quot n i = Z.div n i) by (apply Z.quot_div_nonneg; assumption).
  assert (Hqr : n = i * Z.quot n i + Z.rem n i) by (apply Z.quot_rem; lia).
  assert (Hdm : n = i * Z.div n i + Z.modulo n i) by (apply Z.div_mod; lia).
  rewrite Hqd in Hqr. lia.
Qed.
