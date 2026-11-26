Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.ZArith.Zpow_facts.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_12542514870_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial.
      unfold sp_inv. split; [lia | split; [rewrite Z.pow_0_r; reflexivity | intros k [Hk1 Hk2]; lia]].
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial.
      match goal with H : sp_inv _ _ _ _ |- _ =>
        destruct H as [Hcount [Hp Hnone]]
      end.
      unfold sp_inv. split; [lia | split;
        [rewrite Z.pow_add_r; [rewrite Hp; rewrite Z.pow_1_r; reflexivity | lia | lia]
        | intros k [Hk1 Hk2];
          destruct (Z.eq_dec k count) as [Heq | Hne];
          [subst k; rewrite <- Hp; auto
          | apply Hnone; lia]]].
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. nia.
    + dump_pre_spatial. nia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold is_simple_power_spec.
      split.
      * intros Hcontra. congruence.
      * intros [k Hk].
        destruct (Z_lt_ge_dec (Z.of_nat k) 100) as [Hlt | Hge].
        -- match goal with H : sp_inv _ _ _ _ |- _ =>
             destruct H as [_ [_ Hnone]]
           end.
           assert (Hrange : 0 <= Z.of_nat k < count) by (rewrite H7; lia).
           specialize (Hnone (Z.of_nat k) Hrange).
           rewrite Hk in Hnone. congruence.
        -- assert (2 <= n_pre \/ n_pre = 1) as Hn by lia.
           destruct Hn as [Hn2 | Hn1].
           ++ assert (H100 : INT_MAX < n_pre ^ 100).
              { apply Z.lt_le_trans with (m := 2 ^ 100).
                - lia.
                - apply (Z.pow_le_mono_l 2 n_pre 100); lia. }
              assert (Hx : x_pre <= INT_MAX) by nia.
              assert (Hle : n_pre ^ 100 <= n_pre ^ Z.of_nat k) by (apply (Z.pow_le_mono_r n_pre 100 (Z.of_nat k)); lia).
              rewrite Hk in *. lia.
           ++ subst n_pre.
              match goal with H : sp_inv _ _ _ _ |- _ =>
                destruct H as [_ [_ Hnone]]
              end.
              assert (Hx1 : x_pre <> 1).
              { assert (Hrange : 0 <= 0 < count) by (rewrite H7; lia).
                specialize (Hnone 0 Hrange).
                rewrite Z.pow_0_r in Hnone. congruence. }
              rewrite Z.pow_1_l in Hk by apply Zle_0_nat. congruence.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold is_simple_power_spec.
      split.
      * intros Hcontra. congruence.
      * intros [k Hk].
        destruct (Z_lt_ge_dec (Z.of_nat k) count) as [Hlt | Hge].
        -- match goal with H : sp_inv _ _ _ _ |- _ =>
             destruct H as [_ [_ Hnone]]
           end.
           assert (Hrange : 0 <= Z.of_nat k < count) by (split; [apply Zle_0_nat | lia]).
           specialize (Hnone (Z.of_nat k) Hrange).
           rewrite Hk in Hnone. congruence.
        -- match goal with H : sp_inv _ _ _ _ |- _ =>
             destruct H as [_ [Hp _]]
           end.
           assert (Hle : n_pre ^ count <= n_pre ^ Z.of_nat k) by (apply (Z.pow_le_mono_r n_pre count (Z.of_nat k)); lia).
           assert (Hge2 : n_pre ^ Z.of_nat k >= n_pre ^ count) by lia.
           rewrite Hk in *. rewrite Hp in *.
           lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold is_simple_power_spec.
      split.
      * intros _. exists (Z.to_nat count).
        match goal with H : sp_inv _ _ _ _ |- _ =>
          destruct H as [_ [Hp _]]
        end.
        match goal with Hx : p = x_pre |- _ =>
          rewrite Hx in Hp
        end.
        rewrite Hp. rewrite Z2Nat.id by lia. reflexivity.
      * intros _. discriminate.
Qed.

