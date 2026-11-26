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
From SimpleC.EE.CAV.verify_20260609_13324310484_p080_is_happy Require Import p080_is_happy_goal.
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
  split_pures.
  entailer!.
  - unfold happy_adjacent.
    assert (Hneq : Znth 0 l 0 <> Znth 1 l 0).
    { rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      exact H.
    }
    intros Heq.
    apply Hneq.
    symmetry.
    exact Heq.
  - unfold happy_prefix.
    intros k Hk.
    lia.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  entailer!.
  - unfold happy_adjacent.
    replace (i + 1 - 1) with i by lia.
    replace (i + 1 - 2) with (i - 1) by lia.
    rewrite app_Znth1 in H0 by lia.
    rewrite app_Znth1 in H0 by lia.
    exact H0.
  - unfold happy_prefix.
    intros k Hk.
    assert (HK : k < i \/ k = i) by lia.
    destruct HK as [HK | HK].
    + specialize (H11 k).
      apply H11.
      lia.
    + subst k.
      split.
      * rewrite app_Znth1 in H0 by lia.
        rewrite app_Znth1 in H0 by lia.
        exact H0.
      * split.
        -- rewrite app_Znth1 in H by lia.
           rewrite app_Znth1 in H by lia.
           exact H.
        -- exact H12.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pures.
  entailer!.
  unfold problem_80_spec.
  simpl.
  split.
  - lia.
  - intros j Hj Hbound.
    assert (Hj' : 2 <= j + 2 < i) by lia.
    specialize (H9 (j + 2) Hj').
    unfold happy_window_end in H9.
    destruct H9 as [H9a [H9b H9c]].
    replace (j + 2 - 1) with (j + 1) in H9a by lia.
    replace (j + 2 - 2) with j in H9b by lia.
    replace (j + 2 - 1) with (j + 1) in H9c by lia.
    replace (j + 2 - 2) with j in H9c by lia.
    split.
    + intro Heq.
      apply H9c.
      symmetry.
      exact Heq.
    + split.
      * intro Heq.
        apply H9b.
        symmetry.
        exact Heq.
      * intro Heq.
        apply H9a.
        symmetry.
        exact Heq.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pures.
  entailer!.
  unfold problem_80_spec.
  simpl.
  right.
  exists (i - 2).
  split.
  - lia.
  - split.
    + lia.
    + right.
      left.
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      replace (i - 2 + 2) with i by lia.
      exact (eq_sym H).
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pures.
  entailer!.
  unfold problem_80_spec.
  simpl.
  right.
  exists (i - 2).
  split.
  - lia.
  - split.
    + lia.
    + right.
      right.
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      replace (i - 2 + 1) with (i - 1) by lia.
      replace (i - 2 + 2) with i by lia.
      exact (eq_sym H).
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  split_pures.
  entailer!.
  unfold problem_80_spec.
  simpl.
  right.
  exists 0.
  split.
  - lia.
  - split.
    + lia.
    + left.
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      exact H.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  split_pures.
  entailer!.
  unfold problem_80_spec.
  simpl.
  left.
  lia.
Qed.
