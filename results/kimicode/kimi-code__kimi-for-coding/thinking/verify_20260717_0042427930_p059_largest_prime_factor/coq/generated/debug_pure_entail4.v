Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import p059_largest_prime_factor.
Local Open Scope Z_scope.

Lemma prime_divisor_exists : forall m : Z, 1 < m -> exists p, prime p /\ (p | m).
Proof.
  apply (well_founded_induction (Z.lt_wf 2)
    (fun m => 1 < m -> exists p, prime p /\ (p | m))).
  intros x IH Hx.
  destruct (prime_dec x) as [Hp | Hnp].
  - exists x. split; [exact Hp | apply Z.divide_refl].
  - assert (Hex : exists e, 1 < e < x /\ (e | x)) by (apply not_prime_divide; auto).
    destruct Hex as [e [[He1 He2] Hed]].
    assert (Hrec : 2 <= e < x) by lia.
    destruct (IH e Hrec He1) as [p [Hpp Hdivp]].
    exists p. split; auto. apply Z.divide_trans with e; auto.
Qed.

Lemma entail4_pure :
  forall (n_pre n j : Z),
    n > j -> Z.rem n j = 0 -> 2 <= j -> j <= 46340 -> n <= n_pre -> n_pre <= INT_MAX ->
    lpf_while_inv n_pre n j -> lpf_while_inv n_pre (Z.quot n j) j.
Proof.
  intros n_pre n j Hgt Hrem Hle2 Hle46340 Hlepre Hmax Hinv.
  destruct Hinv as [Hbound [Hn [Hle_n [Hmod [Hpc1 [Hpc2 Hq]]]]]].
  assert (Hdivi : (j | n)) by (rewrite Z.rem_divide; lia).
  assert (Hn_eq : n = j * (Z.quot n j)).
  { assert (Hqr : n = j * (Z.quot n j) + Z.rem n j) by (apply Z.quot_rem; lia).
    assert (Z.rem n j = 0) by lia.
    nia. }
  assert (Hge : Z.quot n j >= j).
  { assert (Hpos : Z.quot n j >= 1) by nia.
    destruct (Z_lt_ge_dec (Z.quot n j) j) as [Hlt | Hge'].
    - assert (Hne : Z.quot n j <> 1).
      { intros Heq1. rewrite Heq1 in Hn_eq. assert (n = j) by nia. lia. }
      assert (Hlt2 : 1 < Z.quot n j < j) by lia.
      destruct (prime_divisor_exists (Z.quot n j) Hlt2) as [p [Hpp Hdivp]].
      assert (Hpn : (p | n)) by (rewrite Hn_eq; apply Z.divide_mul_r; auto).
      assert (Hpi : p < j) by (apply Zdivide_le in Hdivp; auto with zarith; lia).
      destruct (Hpc1 p Hpp) as [Hf | Heq]; try (auto with zarith; lia).
      + contradiction.
      + assert (n > p) by nia. nia.
    - lia. }
  assert (Hii : j * j <= n) by nia.
  unfold lpf_while_inv. repeat split.
  - assert (j <= INT_MAX - 1) by nia. lia.
  - assert (Z.quot n j >= 2) by nia. lia.
  - nia.
  - apply Zdivide_mod. apply Z.divide_trans with n; auto.
    apply Zmod_divide; lia.
  - intros p Hpp Hle_p Hlt_p Hdiv.
    assert (~ (p | n)).
    { intros Hpn. destruct (Hpc1 p Hpp Hle_p Hlt_p Hpn) as [Hf | Heq].
      + contradiction.
      + assert (n > j) by lia. assert (p < j) by lia. nia. }
    contradiction.
  - intros p Hpp Hle_p Hlt_p Hndiv.
    assert (p < j) by lia. nia.
  - intros q0 Hqq Hgt Hdiv.
    assert (Hqn : (q0 | n)) by (apply Hq; auto).
    assert (~ (q0 | j)).
    { intros Hdiv_j. assert (q0 <= j) by (apply Zdivide_le; auto with zarith; lia). lia. }
    destruct (prime_mult q0 Hqq _ _ Hqn) as [Hbad | Hgood]; auto.
    contradiction.
Qed.
