Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260707_22170725756_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260707_22170725756_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p024_largest_divisor.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + nia.
    + assert (i <> 46340).
      {
        intro Hi.
        subst i.
        assert (n_pre = 2147395600) by nia.
        subst n_pre.
        specialize (PreH1).
        compute in PreH1.
        congruence.
      }
      nia.
    + intros k [Hk_low Hk_high].
      assert (k < i \/ k = i) by lia.
      destruct H as [Hlt | Heq].
      * apply PreH5; lia.
      * subst k; exact PreH1.
    + exact PreH6.
    + exact PreH7.
    + exact PreH8.
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_24_spec_z, problem_24_spec.
    repeat split.
    + lia.
    + intros d [Hd_pos Hd_lt] Hd_mod.
      destruct (Nat.eq_dec d 1) as [Hd_one | Hd_not_one].
      * lia.
      * assert (Hd_ge2 : (2 <= d)%nat) by lia.
        set (k := Z.of_nat d).
        assert (Hn_nonneg : 0 <= n_pre) by lia.
        assert (Hn_to_nat : Z.of_nat (Z.to_nat n_pre) = n_pre).
        { apply Z2Nat.id; lia. }
        assert (Hk_ge2 : 2 <= k) by (subst k; lia).
        assert (Hk_pos : 0 < k) by lia.
        assert (Hk_lt_n : k < n_pre).
        {
          subst k.
          rewrite <- Hn_to_nat.
          apply Nat2Z.inj_lt.
          exact Hd_lt.
        }
        assert (Hk_mod : n_pre mod k = 0).
        {
          pose proof (f_equal Z.of_nat Hd_mod) as HmodZ.
          rewrite Nat2Z.inj_mod in HmodZ.
          rewrite Nat2Z.inj_0 in HmodZ.
          rewrite Hn_to_nat in HmodZ.
          subst k; exact HmodZ.
        }
        assert (Hk_rem : Z.rem n_pre k = 0).
        {
          rewrite Z.rem_mod_nonneg by lia.
          exact Hk_mod.
        }
        destruct (Z_lt_ge_dec k i) as [Hk_lt_i | Hk_ge_i].
        -- exfalso.
           specialize (PreH4 k (conj Hk_ge2 Hk_lt_i)).
           exact (PreH4 Hk_rem).
        -- set (q := n_pre / k).
           assert (Hn_eq : n_pre = k * q).
           {
             subst q.
             pose proof (Z.div_mod n_pre k ltac:(lia)) as Hdiv.
             rewrite Hk_mod in Hdiv.
             nia.
           }
           assert (Hq_ge2 : 2 <= q) by nia.
           assert (Hq_lt_i : q < i) by nia.
           assert (Hq_rem : Z.rem n_pre q = 0).
           {
             rewrite Hn_eq.
             apply Z.rem_mul.
             nia.
           }
           exfalso.
           specialize (PreH4 q (conj Hq_ge2 Hq_lt_i)).
           exact (PreH4 Hq_rem).
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_24_spec_z, problem_24_spec.
    rewrite Z.quot_div_nonneg by lia.
    set (q := n_pre / i) in *.
    assert (Hn_nonneg : 0 <= n_pre) by lia.
    assert (Hi_pos : 0 < i) by lia.
    assert (Hi_mod : n_pre mod i = 0).
    {
      rewrite <- Z.rem_mod_nonneg by lia.
      exact PreH1.
    }
    assert (Hn_eq_i : n_pre = i * q).
    {
      subst q.
      pose proof (Z.div_mod n_pre i ltac:(lia)) as Hdiv.
      rewrite Hi_mod in Hdiv.
      nia.
    }
    assert (Hq_pos : 0 < q) by nia.
    assert (Hq_nonneg : 0 <= q) by lia.
    assert (Hq_lt_n : q < n_pre) by nia.
    assert (Hn_to_nat : Z.of_nat (Z.to_nat n_pre) = n_pre).
    { apply Z2Nat.id; lia. }
    split.
    + assert (Hq_rem : Z.rem n_pre q = 0).
      {
        rewrite Hn_eq_i.
        apply Z.rem_mul.
        nia.
      }
      assert (Hq_mod : n_pre mod q = 0).
      {
        rewrite <- Z.rem_mod_nonneg by lia.
        exact Hq_rem.
      }
      rewrite <- Z2Nat.inj_mod by lia.
      rewrite Hq_mod.
      reflexivity.
    + split.
      * apply Nat2Z.inj_lt.
        rewrite !Z2Nat.id by lia.
        exact Hq_lt_n.
      * intros d [Hd_pos Hd_lt] Hd_mod.
        destruct (le_gt_dec d (Z.to_nat q)) as [Hd_le | Hd_gt].
        -- exact Hd_le.
        -- exfalso.
           set (k := Z.of_nat d).
           assert (Hk_pos : 0 < k) by (subst k; lia).
           assert (Hk_lt_n : k < n_pre).
           {
             subst k.
             rewrite <- Hn_to_nat.
             apply Nat2Z.inj_lt.
             exact Hd_lt.
           }
           assert (Hk_gt_q : q < k).
           {
             subst k.
             apply Nat2Z.inj_lt in Hd_gt.
             rewrite Z2Nat.id in Hd_gt by lia.
             exact Hd_gt.
           }
           assert (Hk_mod : n_pre mod k = 0).
           {
             pose proof (f_equal Z.of_nat Hd_mod) as HmodZ.
             rewrite Nat2Z.inj_mod in HmodZ.
             rewrite Nat2Z.inj_0 in HmodZ.
             rewrite Hn_to_nat in HmodZ.
             subst k; exact HmodZ.
           }
           set (p := n_pre / k).
           assert (Hn_eq_k : n_pre = k * p).
           {
             subst p.
             pose proof (Z.div_mod n_pre k ltac:(lia)) as Hdiv.
             rewrite Hk_mod in Hdiv.
             nia.
           }
           assert (Hp_ge2 : 2 <= p) by nia.
           assert (Hp_lt_i : p < i) by nia.
           assert (Hp_rem : Z.rem n_pre p = 0).
           {
             rewrite Hn_eq_k.
             apply Z.rem_mul.
             nia.
           }
           specialize (PreH5 p (conj Hp_ge2 Hp_lt_i)).
           exact (PreH5 Hp_rem).
Qed.
