Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Arith.Wf_nat.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260718_01390017229_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
From SimpleC.EE.CAV.verify_20260718_01390017229_p059_largest_prime_factor Require Import p059_largest_prime_factor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

Lemma proof_of_largest_prime_factor_safety_wit_6 : largest_prime_factor_safety_wit_6.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_while_inv in PreH8.
  lia.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_7 : largest_prime_factor_safety_wit_7.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_while_inv in PreH9.
  lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_inv.
  repeat split.
  - lia.
  - rewrite Z.mod_same; lia.
  - intros p Hpprime Hp2 Hp_lt.
    lia.
  - intros p Hpprime Hp2 Hp_lt Hp_not_div.
    lia.
  - intros q Hqprime Hq_ge Hq_div.
    exact Hq_div.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_inv in PreH8.
  unfold lpf_while_inv.
  destruct PreH8 as [Hn_ge2 [Hmod [Hsmall [Hbound Hlarge]]]].
  assert (Hquot_lt_n : Z.quot n i < n).
  { apply Z.quot_lt_upper_bound; nia. }
  assert (Hi_lt_n : i < n).
  { lia. }
  repeat split.
  - lia.
  - exact Hn_ge2.
  - lia.
  - exact Hmod.
  - exact Hsmall.
  - exact Hbound.
  - intros q Hqprime Hq_gt Hq_div.
    apply Hlarge; try exact Hqprime; try exact Hq_div.
    lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3 : largest_prime_factor_entail_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_while_inv in PreH9.
  destruct PreH9 as [Hi1 [Hn_ge2 [Hi_le_n [Hmod [Hsmall [Hbound Hlarge]]]]]].
  assert (Hprime_factor : forall t, 1 < t -> exists p, Znumtheory.prime p /\ (p | t)).
  {
    intro t0.
    pattern t0.
    apply (well_founded_induction_type (well_founded_ltof _ Z.to_nat)).
    intros t IH Ht.
    destruct (Znumtheory.prime_dec t) as [Ht_prime | Ht_not_prime].
    - exists t.
      split; [exact Ht_prime | apply Z.divide_refl].
    - destruct (Znumtheory.not_prime_divide t Ht Ht_not_prime) as [d [[Hd_gt_1 Hd_lt_t] Hd_div_t]].
      destruct (IH d) as [p [Hp_prime Hp_div_d]].
      + apply Z2Nat.inj_lt; lia.
      + exact Hd_gt_1.
      + exists p.
        split; [exact Hp_prime |].
        destruct Hd_div_t as [u Hu].
        destruct Hp_div_d as [v Hv].
        exists (u * v).
        nia.
  }
  assert (Hdiv_i_n : Z.divide i n).
  { apply Z.rem_divide; lia. }
  destruct Hdiv_i_n as [k Hk].
  assert (Hquot : Z.quot n i = k).
  {
    rewrite Hk.
    rewrite Z.quot_mul; lia.
  }
  assert (Hk_ge_i : i <= k).
  {
    destruct (Z_lt_ge_dec k i) as [Hk_lt_i | Hk_ge_i]; [| lia].
    assert (Hk_gt_1 : 1 < k) by nia.
    destruct (Hprime_factor k Hk_gt_1) as [p [Hpprime Hpdivk]].
    assert (Hp_ge_2 : 2 <= p) by (apply Znumtheory.prime_ge_2; exact Hpprime).
    destruct Hpdivk as [u Hu].
    assert (Hp_le_k : p <= k).
    {
      assert (0 < u) by nia.
      rewrite Hu.
      nia.
    }
    assert (Hp_lt_i : p < i) by lia.
    assert (Hp_div_n : Z.divide p n).
    {
      exists (i * u).
      rewrite Hk, Hu.
      nia.
    }
    destruct (Hsmall p Hpprime Hp_ge_2 Hp_lt_i) as [Hp_not_div_n | Hn_eq_p].
    - contradiction.
    - lia.
  }
  repeat split.
  - exact Hi1.
  - rewrite Hquot.
    lia.
  - rewrite Hquot.
    exact Hk_ge_i.
  - rewrite Hquot.
    apply (proj2 (Z.mod_divide n_pre k ltac:(lia))).
    pose proof (proj1 (Z.mod_divide n_pre n ltac:(lia)) Hmod) as Hn_div_pre.
    destruct Hn_div_pre as [u Hu].
    exists (u * i).
    rewrite Hu, Hk.
    nia.
  - intros p Hpprime Hp2 Hp_lt.
    destruct (Hsmall p Hpprime Hp2 Hp_lt) as [Hp_not_div_n | Hn_eq_p].
    + left.
      intros Hp_div_k.
      assert (Hp_div_n : Z.divide p n).
      {
        destruct Hp_div_k as [t Ht].
        rewrite Hquot in Ht.
        exists (i * t).
        rewrite Hk, Ht.
        nia.
      }
      contradiction.
    + exfalso.
      lia.
  - intros p Hpprime Hp2 Hp_lt Hp_not_div_k.
    replace (n ÷ i) with k by (symmetry; exact Hquot).
    lia.
  - intros q Hqprime Hq_gt Hq_div_pre.
    specialize (Hlarge q Hqprime Hq_gt Hq_div_pre).
    rewrite Hk in Hlarge.
    assert (Hq_not_div_i : ~ Z.divide q i).
    {
      intros Hq_div_i.
      destruct Hq_div_i as [u Hu].
      apply Znumtheory.prime_ge_2 in Hqprime.
      assert (0 < u) by nia.
      rewrite Hu in Hq_gt.
      nia.
    }
    apply Znumtheory.prime_mult in Hlarge; try exact Hqprime.
    destruct Hlarge as [Hq_div_k | Hq_div_i].
    + replace (n ÷ i) with k by (symmetry; exact Hquot).
      exact Hq_div_k.
    + exfalso.
      apply Hq_not_div_i.
      exact Hq_div_i.
  - assert (Hdiv_i_n' : Z.divide i n) by (apply Z.rem_divide; lia).
    destruct Hdiv_i_n' as [k' Hk'].
    rewrite Hk'.
    rewrite Z.quot_mul; nia.
  - assert (Hdiv_i_n' : Z.divide i n) by (apply Z.rem_divide; lia).
    destruct Hdiv_i_n' as [k' Hk'].
    rewrite Hk'.
    rewrite Z.quot_mul; nia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4_1 : largest_prime_factor_entail_wit_4_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_while_inv in PreH8.
  unfold lpf_inv.
  destruct PreH8 as [Hi1 [Hn_ge2 [Hi_le_n [Hmod [Hsmall [Hbound Hlarge]]]]]].
  repeat split.
  - exact Hn_ge2.
  - exact Hmod.
  - intros p Hpprime Hp2 Hp_lt.
    destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
    + exact (Hsmall p Hpprime Hp2 Hp_lt_i).
    + assert (p = i) by lia.
      subst p.
      left.
      intros Hi_div_n.
      destruct Hi_div_n as [t Ht].
      apply PreH1.
      rewrite Ht.
      pose proof (Z.quot_rem (t * i) i ltac:(lia)) as Hqr.
      rewrite Z.quot_mul in Hqr by lia.
      nia.
  - intros p Hpprime Hp2 Hp_lt Hp_not_div_n.
    destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
    + apply Hbound; try exact Hpprime; try exact Hp2; try exact Hp_lt_i; try exact Hp_not_div_n.
    + assert (p = i) by lia.
      subst p.
      lia.
  - intros q Hqprime Hq_ge Hq_div.
    apply Hlarge; try exact Hqprime; try exact Hq_div.
    lia.
  - unfold lpf_while_inv in PreH8.
    tauto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4_2 : largest_prime_factor_entail_wit_4_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_while_inv in PreH9.
  unfold lpf_inv.
  destruct PreH9 as [Hi1 [Hn_ge2 [Hi_le_n [Hmod [Hsmall [Hbound Hlarge]]]]]].
  repeat split.
  - exact Hn_ge2.
  - exact Hmod.
  - intros p Hpprime Hp2 Hp_lt.
    destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
    + exact (Hsmall p Hpprime Hp2 Hp_lt_i).
    + assert (p = i) by lia.
      subst p.
      right.
      lia.
  - intros p Hpprime Hp2 Hp_lt Hp_not_div_n.
    destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
    + apply Hbound; try exact Hpprime; try exact Hp2; try exact Hp_lt_i; try exact Hp_not_div_n.
    + assert (p = i) by lia.
      subst p.
      lia.
  - intros q Hqprime Hq_ge Hq_div.
    apply Hlarge; try exact Hqprime; try exact Hq_div.
    lia.
  - unfold lpf_while_inv in PreH9.
    tauto.
Qed.

Lemma proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold lpf_inv in PreH8.
  destruct PreH8 as [Hn_ge2 [Hmod [Hsmall [Hbound Hlarge]]]].
  assert (Hprime_factor : forall t, 1 < t -> exists p, Znumtheory.prime p /\ (p | t)).
  {
    intro t0.
    pattern t0.
    apply (well_founded_induction_type (well_founded_ltof _ Z.to_nat)).
    intros t IH Ht.
    destruct (Znumtheory.prime_dec t) as [Ht_prime | Ht_not_prime].
    - exists t.
      split; [exact Ht_prime | apply Z.divide_refl].
    - destruct (Znumtheory.not_prime_divide t Ht Ht_not_prime) as [d [[Hd_gt_1 Hd_lt_t] Hd_div_t]].
      destruct (IH d) as [p [Hp_prime Hp_div_d]].
      + apply Z2Nat.inj_lt; lia.
      + exact Hd_gt_1.
      + exists p.
        split; [exact Hp_prime |].
        destruct Hd_div_t as [u Hu].
        destruct Hp_div_d as [v Hv].
        exists (u * v).
        nia.
  }
  unfold problem_59_spec.
  split.
  - destruct (Znumtheory.prime_dec n) as [Hnprime | Hnnotprime].
    + exact Hnprime.
    + exfalso.
      assert (Hn_gt_1 : 1 < n) by lia.
      destruct (Znumtheory.not_prime_divide n Hn_gt_1 Hnnotprime) as [d [[Hd_gt_1 Hd_lt_n] Hd_div_n]].
      destruct (Hprime_factor d Hd_gt_1) as [p [Hpprime Hp_div_d]].
      assert (Hp_ge_2 : 2 <= p) by (apply Znumtheory.prime_ge_2; exact Hpprime).
      assert (Hp_div_n : Z.divide p n).
      {
        destruct Hd_div_n as [u Hu].
        destruct Hp_div_d as [v Hv].
        exists (u * v).
        nia.
      }
      destruct Hp_div_d as [u Hu].
      assert (Hp_lt_n : p < n).
      {
        assert (0 < u) by nia.
        rewrite Hu in Hd_lt_n.
        nia.
      }
      destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
      * destruct (Hsmall p Hpprime Hp_ge_2 Hp_lt_i) as [Hp_not_div_n | Hn_eq_p].
        -- contradiction.
        -- lia.
      * destruct Hp_div_n as [k Hk].
        assert (Hk_gt_1 : 1 < k) by nia.
        assert (Hk_le_quot : k <= n ÷ i).
        {
          apply Z.quot_le_lower_bound; try lia.
          rewrite Hk.
          nia.
        }
        assert (Hk_lt_i : k < i) by lia.
        destruct (Hprime_factor k Hk_gt_1) as [q [Hqprime Hq_div_k]].
        assert (Hq_ge_2 : 2 <= q) by (apply Znumtheory.prime_ge_2; exact Hqprime).
        destruct Hq_div_k as [w Hw].
        assert (Hq_le_k : q <= k).
        {
          assert (0 < w) by nia.
          rewrite Hw.
          nia.
        }
        assert (Hq_lt_i : q < i) by lia.
        assert (Hq_div_n : Z.divide q n).
        {
          exists (p * w).
          rewrite Hk, Hw.
          nia.
        }
        destruct (Hsmall q Hqprime Hq_ge_2 Hq_lt_i) as [Hq_not_div_n | Hn_eq_q].
        -- contradiction.
        -- lia.
  - split.
    + exact (proj1 (Z.mod_divide n_pre n ltac:(lia)) Hmod).
    + intros q [Hqprime Hq_div_pre].
      assert (Hq_ge_2 : 2 <= q) by (apply Znumtheory.prime_ge_2; exact Hqprime).
      destruct (Z_lt_ge_dec q i) as [Hq_lt_i | Hq_ge_i].
      * destruct (Hsmall q Hqprime Hq_ge_2 Hq_lt_i) as [Hq_not_div_n | Hn_eq_q].
        -- apply Hbound; try exact Hqprime; try exact Hq_ge_2; try exact Hq_lt_i; try exact Hq_not_div_n.
        -- lia.
      * specialize (Hlarge q Hqprime Hq_ge_i Hq_div_pre).
        destruct Hlarge as [u Hu].
        assert (0 < u) by nia.
        rewrite Hu.
        nia.
Qed.
