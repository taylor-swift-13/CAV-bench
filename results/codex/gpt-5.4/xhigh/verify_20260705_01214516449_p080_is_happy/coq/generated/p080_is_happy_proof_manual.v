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
From SimpleC.EE.CAV.verify_20260705_01214516449_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (Zlength l + 1) (l ++ 0 :: nil)).
    cancel (((&( "n")) # Int |-> Zlength l)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k Hk.
      lia.
    + dump_pre_spatial.
      unfold happy_adjacent.
      match goal with
      | Hneq : Znth 0 (l ++ 0 :: nil) 0 <> Znth 1 (l ++ 0 :: nil) 0 |- _ =>
          rewrite app_Znth1 in Hneq by lia;
          rewrite app_Znth1 in Hneq by lia;
          intro Heq;
          apply Hneq;
          symmetry;
          exact Heq
      end.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * assert (Hi : i < Zlength l) by (rewrite H6; lia).
        match goal with
        | Hneq1 : Znth i (l ++ 0 :: nil) 0 <> Znth (i - 1) (l ++ 0 :: nil) 0,
          Hneq2 : Znth i (l ++ 0 :: nil) 0 <> Znth (i - 2) (l ++ 0 :: nil) 0 |- _ =>
            rewrite app_Znth1 in Hneq1 by lia;
            rewrite app_Znth1 in Hneq1 by lia;
            rewrite app_Znth1 in Hneq2 by lia;
            rewrite app_Znth1 in Hneq2 by lia;
            unfold happy_window_end, happy_adjacent in *;
            repeat split; assumption
        end.
      * match goal with
        | Hprefix : happy_prefix i l |- _ =>
            apply Hprefix
        end.
        lia.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      match goal with
      | Hneq : Znth i (l ++ 0 :: nil) 0 <> Znth (i - 1) (l ++ 0 :: nil) 0 |- _ =>
          rewrite app_Znth1 in Hneq by lia;
          rewrite app_Znth1 in Hneq by lia;
          exact Hneq
      end.
    + dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try (dump_pre_spatial; auto); try (dump_pre_spatial; lia).
    unfold problem_80_spec, bool_of.
    simpl.
    split.
    + lia.
    + intros k Hk0 Hk2.
      assert (Hi : i = len) by lia.
      subst i.
      unfold happy_prefix in H7.
      specialize (H7 (k + 2)).
      assert (2 <= k + 2 < len) by (rewrite <- H4; lia).
      specialize (H7 H10).
      unfold happy_window_end in H7.
      destruct H7 as [Hneq21 [Hneq20 Hneq10]].
      replace (k + 2 - 1) with (k + 1) in Hneq21 by lia.
      replace (k + 2 - 2) with k in Hneq20 by lia.
      replace (k + 2 - 1) with (k + 1) in Hneq10 by lia.
      replace (k + 2 - 2) with k in Hneq10 by lia.
      repeat split.
      * intro Heq.
        apply Hneq10.
        symmetry.
        exact Heq.
      * intro Heq.
        apply Hneq20.
        symmetry.
        exact Heq.
      * intro Heq.
        apply Hneq21.
        symmetry.
        exact Heq.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try (dump_pre_spatial; auto); try (dump_pre_spatial; lia).
    unfold problem_80_spec, bool_of.
    simpl.
    right.
    exists (i - 2).
    repeat split; try lia.
    right.
    left.
    replace (i - 2 + 2) with i by lia.
    rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H by lia.
    symmetry.
    exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try (dump_pre_spatial; auto); try (dump_pre_spatial; lia).
    unfold problem_80_spec, bool_of.
    simpl.
    right.
    exists (i - 2).
    repeat split; try lia.
    right.
    right.
    replace (i - 2 + 1) with (i - 1) by lia.
    replace (i - 2 + 2) with i by lia.
    rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H by lia.
    symmetry.
    exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (Zlength l + 1) (l ++ 0 :: nil)).
  - split_pures; try (dump_pre_spatial; auto); try (dump_pre_spatial; lia).
    unfold problem_80_spec, bool_of.
    simpl.
    right.
    exists 0.
    repeat split; try lia.
    left.
    replace (0 + 1) with 1 by lia.
    rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H by lia.
    exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (Zlength l + 1) (l ++ 0 :: nil)).
  - split_pures; try (dump_pre_spatial; auto); try (dump_pre_spatial; lia).
    unfold problem_80_spec, bool_of.
    simpl.
    left.
    lia.
Qed.
