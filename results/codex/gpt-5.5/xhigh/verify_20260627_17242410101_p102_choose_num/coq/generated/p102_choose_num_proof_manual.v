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
From SimpleC.EE.CAV.verify_20260627_17242410101_p102_choose_num Require Import p102_choose_num_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p102_choose_num.
Local Open Scope sac.

Lemma proof_of_p102_choose_num_return_wit_1 : p102_choose_num_return_wit_1.
Proof.
  pre_process.
  unfold problem_102_spec.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (Hy_nonneg: 0 <= y_pre) by lia.
    assert (Hy_rem0: Z.rem y_pre 2 = 0).
    { pose proof (Z.rem_bound_pos y_pre 2 Hy_nonneg Z.lt_0_2); lia. }
    assert (Hy_mod0: y_pre mod 2 = 0).
    { rewrite <- (Z.rem_mod_nonneg y_pre 2 Hy_nonneg Z.lt_0_2).
      exact Hy_rem0. }
    assert (Hy_even: Z.even y_pre = true).
    { rewrite Zeven_mod. apply Zeq_is_eq_bool. exact Hy_mod0. }
    split.
    + intros _. repeat split; try lia.
      { exact Hy_even. }
    + intros Hnone.
      exfalso.
      apply Hnone.
      exists y_pre.
      repeat split; try lia.
      exact Hy_even.
Qed.

Lemma proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Proof.
  pre_process.
  unfold problem_102_spec.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (Hy_nonneg: 0 <= y_pre) by lia.
    assert (Hy_rem0: Z.rem y_pre 2 = 0).
    { pose proof (Z.rem_bound_pos y_pre 2 Hy_nonneg Z.lt_0_2); lia. }
    assert (Hy_mod0: y_pre mod 2 = 0).
    { rewrite <- (Z.rem_mod_nonneg y_pre 2 Hy_nonneg Z.lt_0_2).
      exact Hy_rem0. }
    assert (Hy_even: Z.even y_pre = true).
    { rewrite Zeven_mod. apply Zeq_is_eq_bool. exact Hy_mod0. }
    split.
    + intros _. repeat split; try lia.
      { exact Hy_even. }
    + intros Hnone.
      exfalso.
      apply Hnone.
      exists y_pre.
      repeat split; try lia.
      exact Hy_even.
Qed.

Lemma proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Proof.
  pre_process.
  unfold problem_102_spec.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (Hy_nonneg: 0 <= y_pre) by lia.
    assert (Hy_mod1: y_pre mod 2 = 1).
    { rewrite <- (Z.rem_mod_nonneg y_pre 2 Hy_nonneg Z.lt_0_2).
      exact H. }
    assert (Hy_even_false: Z.even y_pre = false).
    {
      rewrite Zeven_mod.
      destruct (Zeq_bool (y_pre mod 2) 0) eqn:Hy_mod0; auto.
      apply Zeq_bool_eq in Hy_mod0.
      lia.
    }
    assert (Hy_minus_even: Z.even (y_pre - 1) = true).
    { rewrite Z.even_sub. rewrite Hy_even_false. reflexivity. }
    split.
    + intros _. repeat split; try lia.
      { exact Hy_minus_even. }
      { intros z' Hz'.
        assert (z' = y_pre) by lia.
        subst z'.
        exact Hy_even_false. }
    + intros Hnone.
      exfalso.
      apply Hnone.
      exists (y_pre - 1).
      repeat split; try lia.
      exact Hy_minus_even.
Qed.

Lemma proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Proof.
  pre_process.
  unfold problem_102_spec.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (Hy_nonneg: 0 <= y_pre) by lia.
    assert (Hy_mod1: y_pre mod 2 = 1).
    { rewrite <- (Z.rem_mod_nonneg y_pre 2 Hy_nonneg Z.lt_0_2).
      exact H. }
    assert (Hy_even_false: Z.even y_pre = false).
    {
      rewrite Zeven_mod.
      destruct (Zeq_bool (y_pre mod 2) 0) eqn:Hy_mod0; auto.
      apply Zeq_bool_eq in Hy_mod0.
      lia.
    }
    split.
    + intros Hex.
      destruct Hex as [z [Hzx [Hzy Hz_even]]].
      assert (z = y_pre) by lia.
      subst z.
      rewrite Hy_even_false in Hz_even.
      discriminate.
    + intros _. reflexivity.
Qed.

Lemma proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.
Proof.
  pre_process.
  unfold problem_102_spec.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    split.
    + intros Hex.
      destruct Hex as [z [Hzx [Hzy _]]].
      lia.
    + intros _. reflexivity.
Qed.
