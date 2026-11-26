Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260624_19153731683_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sp_inv.
      split; [lia |].
      split.
      * rewrite Z.pow_0_r. lia.
      * intros k Hk. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. nia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sp_inv in *.
      destruct H5 as [Hcount0 [Hp Hlt_prev]].
      split; [lia |].
      split.
      * rewrite Hp.
        replace (count + 1) with (Z.succ count) by lia.
        rewrite Z.pow_succ_r by lia.
        ring.
      * intros k Hk.
        assert (Hkcases : k < count \/ k = count) by lia.
        destruct Hkcases as [Hlt | Heq].
        -- apply Hlt_prev; lia.
        -- subst k.
           intro Heqpow.
           apply H.
           rewrite Hp.
           exact Heqpow.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec.
    split.
    + intro Hz. exfalso; lia.
    + intros [k Hpow].
      match goal with
      | Hinv : sp_inv _ _ _ _ |- _ =>
          unfold sp_inv in Hinv;
          destruct Hinv as [_ [Hp Hlt_prev]]
      end.
      assert (Hcases : Z.of_nat k < count \/ count <= Z.of_nat k) by lia.
      destruct Hcases as [Hlt | Hge].
      * pose proof (Hlt_prev (Z.of_nat k) (conj (Nat2Z.is_nonneg k) Hlt)) as Hneq.
        rewrite <- Hpow in Hneq.
        contradiction.
      * assert (Hpow_mono : n_pre ^ count <= n_pre ^ Z.of_nat k).
        { apply Z.pow_le_mono_r; lia. }
        rewrite <- Hp in Hpow_mono.
        rewrite <- Hpow in Hpow_mono.
        lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec.
    split.
    + intro Hz. exfalso; lia.
    + intros [k Hpow].
      match goal with
      | Hinv : sp_inv _ _ _ _ |- _ =>
          unfold sp_inv in Hinv;
          destruct Hinv as [_ [Hp Hlt_prev]]
      end.
      assert (Hcount100 : count = 100) by lia.
      subst count.
      assert (Hp_bound : p <= INT_MAX) by lia.
      rewrite Hp in Hp_bound.
      assert (Hn1 : n_pre = 1).
      { destruct (Z_lt_ge_dec n_pre 2).
        - lia.
        - assert (Hmono : 2 ^ 100 <= n_pre ^ 100).
          { apply Z.pow_le_mono_l. lia. }
          assert (Hbig : INT_MAX < 2 ^ 100).
          { vm_compute. lia. }
          lia.
      }
      subst n_pre.
      assert (Hxneq1 : x_pre <> 1).
      { intro Hx1.
        assert (Hk0 : 0 <= 0 < 100) by lia.
        pose proof (Hlt_prev 0 Hk0) as Hneq.
        simpl in Hneq.
        apply Hneq.
        symmetry; exact Hx1.
      }
      assert (Hpow1 : 1 ^ Z.of_nat k = 1) by (apply Z.pow_1_l; lia).
      rewrite Hpow1 in Hpow.
      exfalso. apply Hxneq1. exact Hpow.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec.
    split; intro Hret.
    2: lia.
    exists (Z.to_nat count).
    match goal with
    | Hinv : sp_inv _ _ _ _ |- _ =>
        unfold sp_inv in Hinv;
        destruct Hinv as [Hcount0 [Hp _]]
    end.
    rewrite <- H.
    repeat rewrite Z2Nat.id by lia.
    exact Hp.
Qed.
