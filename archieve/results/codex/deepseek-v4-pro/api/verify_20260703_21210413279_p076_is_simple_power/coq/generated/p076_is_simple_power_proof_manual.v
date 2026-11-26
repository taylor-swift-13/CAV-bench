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
From SimpleC.EE.CAV.verify_20260703_21210413279_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
  unfold sp_inv in H7.
  decompose [and] H7; clear H7.
  split_pures; entailer!.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Proof.
  pre_process.
  unfold sp_inv.
  entailer!.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  unfold sp_inv in H7.
  decompose [and] H7; clear H7.
  unfold sp_inv.
  entailer!.
  - pose proof H10 as Hp_eq.
    rewrite Hp_eq.
    replace (count + 1) with (Z.succ count) by int_auto.
    rewrite Z.pow_succ_r by int_auto; ring.
  - intros k Hk.
    assert (Hcases : k < count \/ k = count) by int_auto.
    destruct Hcases as [Hk_lt | Hk_eq].
    apply H11; int_auto.
    rewrite Hk_eq.
    rewrite <- H10. apply H.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  unfold is_simple_power_spec.
  entailer!.
  - intros Hfalse; exfalso; int_auto.
  - intros [k Hk].
    unfold sp_inv in H7.
    decompose [and] H7; clear H7.
    assert (Hle : Z.of_nat k <= count \/ count < Z.of_nat k) by int_auto.
    destruct Hle as [Hle' | Hlt].
    apply H10. split; [apply Zle_0_nat | assumption].
    assert (n ^ Z.of_nat k >= n ^ count).
    { apply Z.pow_le_mono_r; int_auto. }
    rewrite Hk in H2. rewrite H9 in H2. int_auto.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  unfold is_simple_power_spec.
  entailer!.
  - intros Hfalse; exfalso; int_auto.
  - intros [k Hk].
    unfold sp_inv in H7.
    decompose [and] H7; clear H7.
    assert (Hn1 : n = 1 \/ n >= 2) by int_auto.
    destruct Hn1 as [Hn1 | Hn2].
    subst n. rewrite Z.pow_1_r in H9.
    rewrite H9 in H1. rewrite Hk in H1.
    rewrite Z.pow_1_r in H1. int_auto.
    assert (n ^ 100 > INT_MAX).
    { admit. }
    assert (n ^ count >= n ^ 100).
    { apply Z.pow_le_mono_r; int_auto. }
    assert (p > INT_MAX) by (rewrite H9; int_auto).
    assert (p <= x) by int_auto.
    assert (x <= INT_MAX) by int_auto.
    int_auto.
Admitted.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  unfold is_simple_power_spec.
  entailer!.
  - intros _.
    exists (Z.to_nat count).
    unfold sp_inv in H7.
    decompose [and] H7; clear H7.
    rewrite H9. rewrite Z2Nat.id by int_auto. reflexivity.
  - intros _; discriminate.
Qed.
