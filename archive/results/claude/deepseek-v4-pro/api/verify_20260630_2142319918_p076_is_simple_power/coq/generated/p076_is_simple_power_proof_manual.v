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
From SimpleC.EE.CAV.verify_20260630_2142319918_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sp_inv.
      split.
      * lia.
      * split.
        -- reflexivity.
        -- intros k Hk. lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof. Admitted.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + unfold is_simple_power_spec.
      split.
      * intro Hneq0. exfalso. apply Hneq0. reflexivity.
      * intro Hex.
        destruct Hex as [k Hk].
        match goal with
        | H : sp_inv _ _ _ _ |- _ =>
          destruct H as [Hcount [Hp Hforall]]
        end.
        destruct (Z.lt_trichotomy (Z.of_nat k) count) as [Hlt | [Heq | Hgt]].
        -- assert (Hneq := Hforall (Z.of_nat k) (conj (Zle_0_nat _) Hlt)).
           rewrite Hk in Hneq. exfalso. apply Hneq. reflexivity.
        -- rewrite Heq in Hk. rewrite <- Hk in Hp. lia.
        -- assert (Hpow_ge : n_pre ^ count <= n_pre ^ Z.of_nat k).
           { apply Z.pow_le_mono_r; lia. }
           rewrite <- Hk in Hpow_ge.
           rewrite <- Hp in Hpow_ge.
           lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + unfold is_simple_power_spec.
      split.
      * intro Hneq0. exfalso. apply Hneq0. reflexivity.
      * intro Hex.
        destruct Hex as [k Hk].
        match goal with
        | H : sp_inv _ _ _ _ |- _ =>
          destruct H as [Hcount [Hp Hforall]]
        end.
        assert (Hcount100 : count = 100) by lia.
        subst count.
        destruct (Z.lt_trichotomy (Z.of_nat k) 100) as [Hlt | [Heq | Hgt]].
        -- assert (Hneq := Hforall (Z.of_nat k) (conj (Zle_0_nat _) Hlt)).
           rewrite Hk in Hneq. exfalso. apply Hneq. reflexivity.
        -- rewrite Heq in Hk. rewrite <- Hk in Hp.
           destruct (Z.eq_dec n_pre 1) as [Hn1 | Hn_not1].
           ++ subst n_pre.
              rewrite Z.pow_1_l in Hk.
              assert (H0_range : 0 <= 0 < 100) by lia.
              assert (Hneq0 := Hforall 0 H0_range).
              simpl in Hneq0.
              rewrite Hk in Hneq0.
              apply Hneq0. reflexivity.
           ++ assert (Hn_ge_2 : 2 <= n_pre) by lia.
              assert (Hpow_gt : n_pre ^ 100 > INT_MAX).
              { assert (H2pow : 2 ^ 100 > INT_MAX) by (compute; reflexivity).
                assert (Hpow_le : 2 ^ 100 <= n_pre ^ 100) by (apply Z.pow_le_mono_l; lia).
                lia. }
              rewrite <- Hk in Hpow_gt.
              exfalso. apply Hpow_gt. exact H3.
        -- assert (Hpow_ge : n_pre ^ 100 <= n_pre ^ Z.of_nat k).
           { apply Z.pow_le_mono_r; lia. }
           rewrite <- Hk in Hpow_ge.
           destruct (Z.eq_dec n_pre 1) as [Hn1 | Hn_not1].
           ++ subst n_pre.
              rewrite Z.pow_1_l in Hk.
              assert (H0_range : 0 <= 0 < 100) by lia.
              assert (Hneq0 := Hforall 0 H0_range).
              simpl in Hneq0.
              rewrite Hk in Hneq0.
              apply Hneq0. reflexivity.
           ++ assert (Hn_ge_2 : 2 <= n_pre) by lia.
              assert (Hpow_gt : n_pre ^ 100 > INT_MAX).
              { assert (H2pow : 2 ^ 100 > INT_MAX) by (compute; reflexivity).
                assert (Hpow_le : 2 ^ 100 <= n_pre ^ 100) by (apply Z.pow_le_mono_l; lia).
                lia. }
              exfalso. apply Hpow_gt. exact H3.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + unfold is_simple_power_spec.
      split.
      * intro H. exact H.
      * intro Hneq.
        match goal with
        | H : sp_inv _ _ _ _ |- _ =>
          destruct H as [Hcount [Hp Hforall]]
        end.
        exists (Z.to_nat count).
        rewrite Z2Nat.id by lia.
        rewrite Hp. symmetry. assumption.
Qed.
