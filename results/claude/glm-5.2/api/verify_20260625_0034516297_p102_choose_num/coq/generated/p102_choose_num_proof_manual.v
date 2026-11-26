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
From SimpleC.EE.CAV.verify_20260625_0034516297_p102_choose_num Require Import p102_choose_num_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260625_0034516297_p102_choose_num.deps Require Import p102_choose_num.
Local Open Scope sac.

Lemma proof_of_p102_choose_num_return_wit_1 : p102_choose_num_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_102_spec.
    split.
    + intros _.
      assert (Hy_even : Z.even y_pre = true).
      { assert (Hrem0 : Z.rem y_pre 2 = 0).
        { pose proof (Z.rem_bound_pos y_pre 2 ltac:(lia) ltac:(lia)) as Hbound.
          lia. }
        assert (Hmod0 : y_pre mod 2 = 0).
        { rewrite <- Z.rem_mod_nonneg by lia. exact Hrem0. }
        rewrite Zmod_even in Hmod0.
        destruct (Z.even y_pre); congruence. }
      repeat split; try lia; auto; intros z' [Hgt Hle]; lia.
    + intros Hnone.
      exfalso. apply Hnone. exists y_pre.
      repeat split; try lia.
      assert (Hrem0 : Z.rem y_pre 2 = 0).
      { pose proof (Z.rem_bound_pos y_pre 2 ltac:(lia) ltac:(lia)) as Hbound.
        lia. }
      assert (Hmod0 : y_pre mod 2 = 0).
      { rewrite <- Z.rem_mod_nonneg by lia. exact Hrem0. }
      rewrite Zmod_even in Hmod0.
      destruct (Z.even y_pre); congruence.
Qed.

Lemma proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_102_spec.
    split.
    + intros _.
      assert (Hy_even : Z.even y_pre = true).
      { assert (Hrem0 : Z.rem y_pre 2 = 0).
        { pose proof (Z.rem_bound_pos y_pre 2 ltac:(lia) ltac:(lia)) as Hbound.
          lia. }
        assert (Hmod0 : y_pre mod 2 = 0).
        { rewrite <- Z.rem_mod_nonneg by lia. exact Hrem0. }
        rewrite Zmod_even in Hmod0.
        destruct (Z.even y_pre); congruence. }
      repeat split; try lia; auto; intros z' [Hgt Hle]; lia.
    + intros Hnone.
      exfalso. apply Hnone. exists y_pre.
      repeat split; try lia.
      assert (Hrem0 : Z.rem y_pre 2 = 0).
      { pose proof (Z.rem_bound_pos y_pre 2 ltac:(lia) ltac:(lia)) as Hbound.
        lia. }
      assert (Hmod0 : y_pre mod 2 = 0).
      { rewrite <- Z.rem_mod_nonneg by lia. exact Hrem0. }
      rewrite Zmod_even in Hmod0.
      destruct (Z.even y_pre); congruence.
Qed.

Lemma proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_102_spec.
    assert (Hy_nonneg : 0 <= y_pre) by lia.
    assert (Hy_mod1 : y_pre mod 2 = 1).
    { rewrite <- Z.rem_mod_nonneg by lia. exact H. }
    assert (Hy_even_false : Z.even y_pre = false).
    { rewrite Zmod_even in Hy_mod1.
      destruct (Z.even y_pre); congruence. }
    assert (Hy_minus_even : Z.even (y_pre - 1) = true).
    { assert (Hmodm1 : (y_pre - 1) mod 2 = 0).
      { rewrite Zminus_mod. rewrite Hy_mod1. reflexivity. }
      rewrite Zmod_even in Hmodm1.
      destruct (Z.even (y_pre - 1)); congruence. }
    split.
    + intros _.
      repeat split; try lia; auto.
      intros z' [Hgt Hle].
      assert (z' = y_pre) by lia.
      subst z'. exact Hy_even_false.
    + intros Hnone.
      exfalso. apply Hnone. exists (y_pre - 1).
      repeat split; try lia; exact Hy_minus_even.
Qed.

Lemma proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_102_spec.
    assert (Hy_mod1 : y_pre mod 2 = 1).
    { rewrite <- Z.rem_mod_nonneg by lia. exact H. }
    assert (Hy_even_false : Z.even y_pre = false).
    { rewrite Zmod_even in Hy_mod1.
      destruct (Z.even y_pre); congruence. }
    split.
    + intros [z [Hzx [Hzy Hz_even]]].
      exfalso.
      assert (z = y_pre) by lia.
      subst z. congruence.
    + intros _. reflexivity.
Qed.

Lemma proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_102_spec.
    split.
    + intros [z [Hzx [Hzy Hz_even]]]. lia.
    + intros _. reflexivity.
Qed.
