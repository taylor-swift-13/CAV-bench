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
From SimpleC.EE.CAV.verify_20260620_22394019816_p102_choose_num Require Import p102_choose_num_goal.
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
  unfold p102_choose_num_return_wit_1.
  pre_process; entailer!.
  unfold problem_102_spec.
  assert (Hy_rem0: Z.rem y_pre 2 = 0).
  { pose proof (Z.rem_bound_pos y_pre 2 ltac:(lia) Z.lt_0_2). lia. }
  assert (Hy_mod0: y_pre mod 2 = 0).
  { rewrite <- (Z.rem_mod_nonneg y_pre 2 ltac:(lia) Z.lt_0_2).
    exact Hy_rem0. }
  assert (Hy_even: Z.even y_pre = true).
  { rewrite Zeven_mod, Hy_mod0. reflexivity. }
  split.
  - intros _.
    split; [exact Hy_even |].
    split; [lia |].
    split; [lia |].
    intros z' Hz'. assert (z' <= y_pre) by lia. lia.
  - intros Hnone.
    exfalso; apply Hnone.
    exists y_pre. repeat split; try lia; exact Hy_even.
Qed.

Lemma proof_of_p102_choose_num_return_wit_2 : p102_choose_num_return_wit_2.
Proof.
  unfold p102_choose_num_return_wit_2.
  pre_process; entailer!.
  unfold problem_102_spec.
  assert (Hy_rem0: Z.rem y_pre 2 = 0).
  { pose proof (Z.rem_bound_pos y_pre 2 ltac:(lia) Z.lt_0_2). lia. }
  assert (Hy_mod0: y_pre mod 2 = 0).
  { rewrite <- (Z.rem_mod_nonneg y_pre 2 ltac:(lia) Z.lt_0_2).
    exact Hy_rem0. }
  assert (Hy_even: Z.even y_pre = true).
  { rewrite Zeven_mod, Hy_mod0. reflexivity. }
  split.
  - intros _.
    split; [exact Hy_even |].
    split; [lia |].
    split; [lia |].
    intros z' Hz'. assert (z' <= y_pre) by lia. lia.
  - intros Hnone.
    exfalso; apply Hnone.
    exists y_pre. repeat split; try lia; exact Hy_even.
Qed.

Lemma proof_of_p102_choose_num_return_wit_3 : p102_choose_num_return_wit_3.
Proof.
  unfold p102_choose_num_return_wit_3.
  pre_process; entailer!.
  unfold problem_102_spec.
  assert (Hy_mod1: y_pre mod 2 = 1).
  { rewrite <- (Z.rem_mod_nonneg y_pre 2 ltac:(lia) Z.lt_0_2).
    exact H. }
  assert (Hy_odd: Z.odd y_pre = true).
  { rewrite Zodd_mod, Hy_mod1. reflexivity. }
  assert (Hy_even_false: Z.even y_pre = false).
  { apply Bool.negb_true_iff. rewrite Z.negb_even. exact Hy_odd. }
  assert (Hres_even: Z.even (y_pre - 1) = true).
  { change (Z.even (y_pre - 1) = true) with (Z.even (Z.pred y_pre) = true).
    rewrite Z.even_pred, Hy_odd. reflexivity. }
  split.
  - intros _.
    split; [exact Hres_even |].
    split; [lia |].
    split; [lia |].
    intros z' Hz'.
    assert (z' = y_pre) by lia.
    subst z'. exact Hy_even_false.
  - intros Hnone.
    exfalso; apply Hnone.
    exists (y_pre - 1). repeat split; try lia; exact Hres_even.
Qed.

Lemma proof_of_p102_choose_num_return_wit_4 : p102_choose_num_return_wit_4.
Proof.
  unfold p102_choose_num_return_wit_4.
  pre_process; entailer!.
  unfold problem_102_spec.
  assert (Hy_mod1: y_pre mod 2 = 1).
  { rewrite <- (Z.rem_mod_nonneg y_pre 2 ltac:(lia) Z.lt_0_2).
    exact H. }
  assert (Hy_odd: Z.odd y_pre = true).
  { rewrite Zodd_mod, Hy_mod1. reflexivity. }
  assert (Hy_even_false: Z.even y_pre = false).
  { apply Bool.negb_true_iff. rewrite Z.negb_even. exact Hy_odd. }
  split.
  - intros Hex.
    exfalso.
    destruct Hex as [z [Hxz [Hzy Hz_even]]].
    assert (z = y_pre) by lia.
    subst z. rewrite Hy_even_false in Hz_even. discriminate.
  - intros _. reflexivity.
Qed.

Lemma proof_of_p102_choose_num_return_wit_5 : p102_choose_num_return_wit_5.
Proof.
  unfold p102_choose_num_return_wit_5.
  pre_process; entailer!.
  unfold problem_102_spec.
  split.
  - intros Hex.
    exfalso.
    destruct Hex as [z [Hxz [Hzy _]]].
    lia.
  - intros _. reflexivity.
Qed.
