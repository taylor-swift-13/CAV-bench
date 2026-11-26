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
From SimpleC.EE.CAV.verify_20260703_1235326514_p076_is_simple_power Require Import p076_is_simple_power_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p076_is_simple_power.
Local Open Scope sac.

Lemma proof_of_p076_is_simple_power_safety_wit_5 : p076_is_simple_power_safety_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Proof.
  intros n_pre x_pre.
  repeat (split_pure_spatial || split_pures).
  all: Intros_p H1; Intros_p H2; Intros_p H3; Intros_p H4; Intros_p H5.
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  dump_pre_spatial.
  unfold sp_inv. split.
  - lia.
  - split.
    + symmetry; apply Z.pow_0_r.
    + intros k [Hk1 Hk2]. lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  intros n_pre x_pre count p.
  repeat (split_pure_spatial || split_pures).
  all: Intros_p H1; Intros_p H2; Intros_p H3; Intros_p H4; Intros_p H5; Intros_p H6; Intros_p H7; Intros_p H8.
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; nia).
  dump_pre_spatial.
  unfold sp_inv in H8. destruct H8 as [Hc [Hp Hk]].
  unfold sp_inv. split.
  - lia.
  - split.
    + rewrite Hp. rewrite Z.mul_comm.
      rewrite <- Z.pow_succ_r by exact Hc.
      reflexivity.
    + intros k [Hk1 Hk2].
      destruct (Z_lt_le_dec k count) as [Hklt | Hkge].
      * apply Hk. split; lia.
      * assert (k = count) by lia. subst k.
        rewrite <- Hp. exact H1.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  intros n_pre x_pre count p.
  repeat (split_pure_spatial || split_pures).
  all: Intros_p H1; Intros_p H2; Intros_p H3; Intros_p H4; Intros_p H5; Intros_p H6; Intros_p H7; Intros_p H8.
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  dump_pre_spatial.
  unfold sp_inv in H8. destruct H8 as [Hc [Hp Hk]].
  unfold is_simple_power_spec. split.
  - intros _. exists (Z.to_nat count).
    rewrite (Z2Nat.id count Hc). rewrite <- Hp. lia.
  - intros _. discriminate.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  intros n_pre x_pre count p.
  repeat (split_pure_spatial || split_pures).
  all: Intros_p H1; Intros_p H2; Intros_p H3; Intros_p H4; Intros_p H5; Intros_p H6.
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  dump_pre_spatial.
  unfold sp_inv in H6. destruct H6 as [Hc [Hp Hk]].
  unfold is_simple_power_spec. split.
  - intro H. exfalso. apply H. reflexivity.
  - intro Hex. exfalso.
    destruct Hex as [k Hkx].
    assert (Hkz : 0 <= Z.of_nat k) by apply Nat2Z.is_nonneg.
    rewrite Hp in H1.
    rewrite Hkx in H1.
    assert (Hgt : count > Z.of_nat k).
    { destruct (Z_le_gt_dec count (Z.of_nat k)) as [Hle | Hgt].
      - exfalso. pose proof (Z.pow_le_mono_r n_pre count (Z.of_nat k) ltac:(lia) Hle) as Hle2. lia.
      - exact Hgt. }
    assert (Hne : n_pre ^ (Z.of_nat k) <> x_pre).
    { apply Hk. split; lia. }
    rewrite <- Hkx in Hne. lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  intros n_pre x_pre count p.
  repeat (split_pure_spatial || split_pures).
  all: Intros_p H1; Intros_p H2; Intros_p H3; Intros_p H4; Intros_p H5; Intros_p H6; Intros_p H7.
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  dump_pre_spatial.
  unfold sp_inv in H7. destruct H7 as [Hc [Hp Hk]].
  unfold is_simple_power_spec. split.
  - intro H. exfalso. apply H. reflexivity.
  - intro Hex. exfalso.
    destruct Hex as [k Hkx].
    assert (Hkz : 0 <= Z.of_nat k) by apply Nat2Z.is_nonneg.
    destruct (Z_le_gt_dec 2 n_pre) as [Hle | Hgt].
    + (* n_pre >= 2 *)
      pose proof (Z.pow_le_mono_r n_pre 100 count ltac:(lia) ltac:(lia)) as Hpow1.
      pose proof (Z.pow_le_mono_l 2 n_pre 100 ltac:(lia)) as Hpow2.
      assert (H2pow : 2 ^ 100 > 2147483647) by (vm_compute; auto).
      rewrite Hp in H2.
      lia.
    + (* n_pre = 1 *)
      assert (Hn1 : n_pre = 1) by lia.
      assert (H1pow : 1 ^ (Z.of_nat k) = 1).
      { rewrite <- (Z2Nat.id (Z.of_nat k) Hkz).
        change 1 with (Z.of_nat 1).
        rewrite <- Nat2Z.inj_pow. rewrite Nat.pow_1_l. reflexivity. }
      rewrite Hn1 in Hkx. rewrite H1pow in Hkx.
      assert (Hinv0 : n_pre ^ 0 <> x_pre).
      { apply Hk. split; lia. }
      rewrite Hn1 in Hinv0. rewrite Z.pow_0_r in Hinv0.
      lia.
Qed.
