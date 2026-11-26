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
From SimpleC.EE.CAV.verify_20260620_09562127431_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
  split_pures.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia.
    unfold sp_inv.
    repeat split; try lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try nia.
    unfold sp_inv in H11.
    destruct H11 as [Hcount_nonneg [Hp Hnot_before]].
    unfold sp_inv.
    repeat split; try nia.
    + rewrite Hp.
      replace (count + 1) with (Z.succ count) by lia.
      rewrite Z.pow_succ_r by lia.
      nia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k count) as [Hlt | Hge].
      * apply Hnot_before. lia.
      * assert (k = count) by lia.
        subst k.
        rewrite <- Hp.
        exact H.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec.
    split.
    + intros Hfalse. lia.
    + intros [k Hx].
      exfalso.
      unfold sp_inv in H9.
      destruct H9 as [Hcount_nonneg [Hp Hnot_before]].
      set (kz := Z.of_nat k) in *.
      assert (Hkz_nonneg : 0 <= kz) by (subst kz; lia).
      destruct (Z_lt_ge_dec kz count) as [Hlt | Hge].
      * apply (Hnot_before kz ltac:(lia)).
        symmetry; exact Hx.
      * assert (Hp_le_x : p <= x_pre).
        {
          rewrite Hp.
          rewrite Hx.
          apply Z.pow_le_mono_r; lia.
        }
        nia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec.
    split.
    + intros Hfalse. lia.
    + intros [k Hx].
      exfalso.
      unfold sp_inv in H10.
      destruct H10 as [Hcount_nonneg [Hp Hnot_before]].
      assert (Hcount100 : count = 100) by lia.
      subst count.
      assert (Hn_eq_1 : n_pre = 1).
      {
        destruct (Z_lt_ge_dec n_pre 2) as [Hnlt | Hnge].
        - lia.
        - assert (Hpow_le : 2 ^ 100 <= n_pre ^ 100).
          { apply Z.pow_le_mono_l; lia. }
          assert (Hnpow_le_int : n_pre ^ 100 <= INT_MAX).
          { rewrite <- Hp. lia. }
          assert (Hpow_big : INT_MAX < 2 ^ 100) by (compute; lia).
          lia.
      }
      subst n_pre.
      assert (Hx1 : x_pre = 1).
      {
        rewrite Hx.
        rewrite Z.pow_1_l by lia.
        reflexivity.
      }
      pose proof (Hnot_before 0 ltac:(lia)) as Hnot0.
      rewrite Z.pow_1_l in Hnot0 by lia.
      lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec.
    split.
    + intros _. exists (Z.to_nat count).
      unfold sp_inv in H11.
      destruct H11 as [Hcount_nonneg [Hp _]].
      rewrite <- H.
      rewrite Hp.
      rewrite Z2Nat.id by lia.
      reflexivity.
    + intros _. lia.
Qed.
