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
From SimpleC.EE.CAV.verify_20260620_12173632050_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process; entailer!.
  unfold problem_80_spec, string_bridge.bool_of; simpl.
  left; lia.
Qed. 

Lemma proof_of_p080_is_happy_entail_wit_3 : p080_is_happy_entail_wit_3.
Proof.
  pre_process; entailer!.
  unfold problem_80_spec, string_bridge.bool_of; simpl.
  right; exists 0.
  repeat split; try lia.
  left.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  exact H.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  exact H.
Qed. 

Lemma proof_of_p080_is_happy_entail_wit_4 : p080_is_happy_entail_wit_4.
Proof.
  pre_process; entailer!.
  - unfold happy_adjacent.
    rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H by lia.
    intro Heq; apply H; symmetry; exact Heq.
  - unfold happy_prefix.
    intros k Hk; lia.
Qed. 

Lemma proof_of_p080_is_happy_entail_wit_6 : p080_is_happy_entail_wit_6.
Proof.
  pre_process; entailer!.
  unfold problem_80_spec, string_bridge.bool_of; simpl.
  right; exists (idx - 2).
  repeat split; try lia.
  right; right.
  replace (idx - 2 + 1) with (idx - 1) by lia.
  replace (idx - 2 + 2) with idx by lia.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  symmetry; exact H.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  exact H.
Qed. 

Lemma proof_of_p080_is_happy_entail_wit_7 : p080_is_happy_entail_wit_7.
Proof.
  pre_process; entailer!.
  unfold problem_80_spec, string_bridge.bool_of; simpl.
  right; exists (idx - 2).
  repeat split; try lia.
  right; left.
  replace (idx - 2 + 2) with idx by lia.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  symmetry; exact H.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H by lia.
  exact H.
Qed. 

Lemma proof_of_p080_is_happy_entail_wit_8 : p080_is_happy_entail_wit_8.
Proof.
  pre_process; entailer!.
  - unfold happy_adjacent.
    replace (idx + 1 - 1) with idx by lia.
    replace (idx + 1 - 2) with (idx - 1) by lia.
    rewrite app_Znth1 in H0 by lia.
    rewrite app_Znth1 in H0 by lia.
    exact H0.
  - unfold happy_prefix in *.
    intros k Hk.
    destruct (Z.eq_dec k idx) as [-> | Hneq].
    + unfold happy_window_end.
      repeat split.
      * rewrite app_Znth1 in H0 by lia.
        rewrite app_Znth1 in H0 by lia.
        exact H0.
      * rewrite app_Znth1 in H by lia.
        rewrite app_Znth1 in H by lia.
        exact H.
      * unfold happy_adjacent in H8.
        exact H8.
    + apply H7; lia.
Qed. 

Lemma proof_of_p080_is_happy_entail_wit_9 : p080_is_happy_entail_wit_9.
Proof.
  pre_process; entailer!.
  - assert (idx = len) by lia; subst.
    cancel (&( "i") # Int |-> Zlength l).
  - unfold problem_80_spec, string_bridge.bool_of; simpl.
    assert (idx = len) by lia; subst.
    split; [lia |].
    intros i Hi Hlen.
    specialize (H5 (i + 2)).
    unfold happy_window_end in H5.
    assert (2 <= i + 2 < Zlength l) as Hk by lia.
    specialize (H5 Hk).
    replace (i + 2 - 1) with (i + 1) in H5 by lia.
    replace (i + 2 - 2) with i in H5 by lia.
    destruct H5 as [Hnext [Hcur Hprev]].
    repeat split; intro Heq.
    + apply Hprev; symmetry; exact Heq.
    + apply Hcur; symmetry; exact Heq.
    + apply Hnext; symmetry; exact Heq.
  - assert (idx = len) by lia; subst.
    exact H5.
Qed. 
