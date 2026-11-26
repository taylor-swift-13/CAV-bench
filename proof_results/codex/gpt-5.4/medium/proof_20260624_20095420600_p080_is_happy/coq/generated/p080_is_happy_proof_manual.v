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
From SimpleC.EE.CAV.proof_20260624_20095420600_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; exact H5).
  all: try (dump_pre_spatial; exact H7).
  all: try (dump_pre_spatial; exact H8).
  all: try (
    dump_pre_spatial;
    unfold happy_prefix;
    intros k Hk;
    lia).
  all: try (
    dump_pre_spatial;
    unfold happy_adjacent;
    intro Heq;
    apply H;
    rewrite !app_Znth1 by lia;
    symmetry;
    exact Heq).
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; exact H4).
  all: try (dump_pre_spatial; exact H6).
  all: try (dump_pre_spatial; exact H7).
  all: try (
    dump_pre_spatial;
    unfold happy_prefix in *;
    intros k Hk;
    destruct (Z.eq_dec k i) as [-> | Hneq];
    [unfold happy_window_end, happy_adjacent in *;
     repeat split;
     [rewrite !app_Znth1 in H0 by lia; exact H0
     |rewrite !app_Znth1 in H by lia; exact H
     |exact H11]
    |apply H10; lia]).
  all: try (
    dump_pre_spatial;
    unfold happy_adjacent;
    replace (i + 1 - 1) with i by lia;
    replace (i + 1 - 2) with (i - 1) by lia;
    rewrite !app_Znth1 in H0 by lia;
    exact H0).
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      auto.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      rewrite Z.eqb_refl.
      split; [lia |].
      intros k Hk1 Hk2.
      assert (Hki : 2 <= k + 2 < i) by lia.
      unfold happy_prefix in H8.
      specialize (H8 (k + 2) Hki).
      unfold happy_window_end in H8.
      destruct H8 as [H21 [H20 H10]].
      replace (k + 2 - 1) with (k + 1) in H21 by lia.
      replace (k + 2 - 2) with k in H20 by lia.
      replace (k + 2 - 1) with (k + 1) in H10 by lia.
      replace (k + 2 - 2) with k in H10 by lia.
      repeat split.
      * intro Heq; apply H10; symmetry; exact Heq.
      * intro Heq; apply H20; symmetry; exact Heq.
      * intro Heq; apply H21; symmetry; exact Heq.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      auto.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      change (Z.eqb 0 1) with false.
      right.
      exists (i - 2).
      repeat split; try lia.
      right; left.
      replace (i - 2 + 2) with i by lia.
      rewrite !app_Znth1 in H by lia.
      symmetry.
      exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      auto.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      change (Z.eqb 0 1) with false.
      right.
      exists (i - 2).
      repeat split; try lia.
      right; right.
      replace (i - 2 + 1) with (i - 1) by lia.
      replace (i - 2 + 2) with i by lia.
      rewrite !app_Znth1 in H by lia.
      symmetry.
      exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      auto.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      change (Z.eqb 0 1) with false.
      right.
      exists 0.
      repeat split; try lia.
      left.
      rewrite !app_Znth1 in H by lia.
      exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      auto.
    + dump_pre_spatial.
      unfold problem_80_spec, string_bridge.bool_of.
      change (Z.eqb 0 1) with false.
      left.
      lia.
Qed.
