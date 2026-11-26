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
From SimpleC.EE.CAV.verify_20260626_14445230514_p076_is_simple_power Require Import p076_is_simple_power_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p076_is_simple_power.
Local Open Scope sac.

Lemma proof_of_p076_is_simple_power_safety_wit_5 : p076_is_simple_power_safety_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia.
    unfold sp_inv.
    split; [lia|].
    split; [rewrite Z.pow_0_r; reflexivity|].
    intros k Hk; lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try nia.
    match goal with
    | Hinv : sp_inv _ _ _ _ |- _ =>
        unfold sp_inv in Hinv;
        destruct Hinv as [Hcount_nonneg [Hp Hnot]]
    end.
    unfold sp_inv.
    split; [lia|].
    split.
    + replace (count + 1) with (Z.succ count) by lia.
      rewrite Z.pow_succ_r by lia.
      rewrite <- Hp.
      ring.
    + intros k Hk.
      destruct (Z_lt_ge_dec k count) as [Hlt | Hge].
      * apply Hnot; lia.
      * assert (k = count) by lia.
        subst k.
        rewrite <- Hp.
        assumption.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    match goal with
    | Hinv : sp_inv _ _ _ _ |- _ =>
        unfold sp_inv in Hinv;
        destruct Hinv as [Hcount_nonneg [Hp Hnot]]
    end.
    unfold is_simple_power_spec.
    split; intro Hspec.
    + lia.
    + destruct Hspec as [k Hk].
      destruct (Z_lt_ge_dec (Z.of_nat k) count) as [Hlt | Hge].
      * exfalso.
        apply (Hnot (Z.of_nat k)).
        -- lia.
        -- symmetry; assumption.
      * assert (Hle_pow : p <= n_pre ^ Z.of_nat k).
        { rewrite Hp.
          apply Z.pow_le_mono_r; lia. }
        lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    match goal with
    | Hinv : sp_inv _ _ _ _ |- _ =>
        unfold sp_inv in Hinv;
        destruct Hinv as [Hcount_nonneg [Hp Hnot]]
    end.
    unfold is_simple_power_spec.
    split; intro Hspec.
    + lia.
    + destruct Hspec as [k Hk].
      assert (Hcount100 : count = 100) by lia.
      subst count.
      destruct (Z.eq_dec n_pre 1) as [Hn1 | Hn1].
      * exfalso.
        apply (Hnot 0).
        -- lia.
        -- rewrite Hn1.
           rewrite Z.pow_0_r.
           rewrite Hn1 in Hk.
           rewrite Z.pow_1_l in Hk by lia.
           symmetry; assumption.
      * assert (Hn2 : 2 <= n_pre) by lia.
        assert (Hpow_low : 2 ^ 100 <= n_pre ^ 100).
        { apply Z.pow_le_mono_l; lia. }
        assert (Hpow31 : 2 ^ 31 <= 2 ^ 100).
        { apply Z.pow_le_mono_r; lia. }
        assert (Hbig31 : 2147483647 < 2 ^ 31).
        { change (2 ^ 31) with 2147483648; lia. }
        assert (Hle_max : 2 ^ 31 <= 2147483647).
        { eapply Z.le_trans; [exact Hpow31|].
          eapply Z.le_trans; [exact Hpow_low|].
          rewrite <- Hp.
          eapply Z.le_trans; [exact H0|exact H2]. }
        exfalso.
        pose proof (Z.le_lt_trans _ _ _ Hle_max Hbig31) as Hcontra.
        apply (Z.lt_irrefl (2 ^ 31)); exact Hcontra.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    match goal with
    | Hinv : sp_inv _ _ _ _ |- _ =>
        unfold sp_inv in Hinv;
        destruct Hinv as [Hcount_nonneg [Hp Hnot]]
    end.
    unfold is_simple_power_spec.
    split; intro Hspec.
    + exists (Z.to_nat count).
      rewrite Z2Nat.id by lia.
      subst p.
      assumption.
    + lia.
Qed.
