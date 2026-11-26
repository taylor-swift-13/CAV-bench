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
From SimpleC.EE.CAV.verify_20260702_15494424447_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
  match goal with Hsp: sp_inv _ _ _ _ |- _ =>
    unfold sp_inv in Hsp; destruct Hsp as [Hc [Hpc Hforall]] end.
  split_pures.
  - dump_pre_spatial. nia.
  - dump_pre_spatial.
    assert (Hp : 1 <= p).
    { rewrite Hpc.
      pose proof (Z.pow_pos_nonneg n_pre count ltac:(lia) Hc) as Hpos.
      lia. }
    nia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sp_inv. split.
      * lia.
      * split.
        -- symmetry. apply Z.pow_0_r.
        -- intros k [Hk1 Hk2]. lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with Hsp: sp_inv _ _ _ _ |- _ =>
        unfold sp_inv in Hsp; destruct Hsp as [Hc [Hpc Hforall]] end.
      unfold sp_inv. split.
      * lia.
      * split.
        -- rewrite Hpc.
           replace (count + 1) with (Z.succ count) by lia.
           rewrite Z.pow_succ_r by exact Hc.
           ring.
        -- intros k [Hk1 Hk2].
           destruct (Z_lt_le_dec k count) as [Hk_lt | Hk_ge].
           ++ apply (Hforall k). split; [exact Hk1 | exact Hk_lt].
           ++ assert (k = count) by lia. subst k.
              congruence.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    match goal with Hsp: sp_inv _ _ _ _ |- _ =>
      unfold sp_inv in Hsp; destruct Hsp as [Hc [Hpc Hforall]] end.
    unfold is_simple_power_spec.
    split.
    + intro Hne. exfalso. apply Hne. reflexivity.
    + intro Hex. destruct Hex as [k Hk].
      exfalso.
      destruct (Z_lt_le_dec (Z.of_nat k) count) as [Hk_lt | Hk_ge].
      * assert (Hneq : n_pre ^ (Z.of_nat k) <> x_pre).
        { apply Hforall. split; [apply Nat2Z.is_nonneg | exact Hk_lt]. }
        congruence.
      * assert (Hn_pos : 0 < n_pre) by lia.
        assert (Hle : n_pre ^ count <= n_pre ^ (Z.of_nat k)).
        { apply Z.pow_le_mono_r; assumption. }
        lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    match goal with Hsp: sp_inv _ _ _ _ |- _ =>
      unfold sp_inv in Hsp; destruct Hsp as [Hc [Hpc Hforall]] end.
    unfold is_simple_power_spec.
    split.
    + intro Hne. exfalso. apply Hne. reflexivity.
    + intro Hex. destruct Hex as [k Hk].
      exfalso.
      destruct (Z_lt_le_dec (Z.of_nat k) count) as [Hk_lt | Hk_ge].
      * assert (Hneq : n_pre ^ (Z.of_nat k) <> x_pre).
        { apply Hforall. split; [apply Nat2Z.is_nonneg | exact Hk_lt]. }
        congruence.
      * destruct (Z.eq_dec n_pre 1) as [Hn1 | Hn1].
        -- assert (Hnpow : n_pre ^ (Z.of_nat k) = 1).
           { rewrite Hn1. apply Z.pow_1_l. apply Nat2Z.is_nonneg. }
           rewrite Hnpow in Hk.
           assert (Hneq : n_pre ^ 0 <> x_pre).
           { apply Hforall. split; [lia | lia]. }
           rewrite Hn1 in Hneq. rewrite Z.pow_0_r in Hneq.
           lia.
        -- assert (Hn2 : 2 <= n_pre) by lia.
           assert (Hn_pos : 0 < n_pre) by lia.
           assert (H2le : 2 ^ count <= n_pre ^ count).
           { apply Z.pow_le_mono_l. lia. }
           assert (H2pow100 : 2 ^ 100 <= 2 ^ count).
           { apply Z.pow_le_mono_r; [lia | lia]. }
           assert (Hbig : 2 ^ 100 <= n_pre ^ count) by lia.
           assert (H2pow100_gt : 2 ^ 100 > INT_MAX) by nia.
           lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    match goal with Hsp: sp_inv _ _ _ _ |- _ =>
      unfold sp_inv in Hsp; destruct Hsp as [Hc [Hpc Hforall]] end.
    unfold is_simple_power_spec.
    split.
    + intro Hdummy1.
      exists (Z.to_nat count).
      rewrite (Z2Nat.id count Hc).
      congruence.
    + intro Hdummy2. lia.
Qed.
