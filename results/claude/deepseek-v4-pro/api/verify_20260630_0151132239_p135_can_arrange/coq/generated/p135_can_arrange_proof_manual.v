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
From SimpleC.EE.CAV.verify_20260630_0151132239_p135_can_arrange Require Import p135_can_arrange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p135_can_arrange.
Local Open Scope sac.

Lemma cp_range : forall i l m, can_arrange_prefix i l m -> (0 <= i <= Zlength l)%Z.
Proof. intros. red in H. destruct H as [? [? [? ?]]]. assumption. Defined.

Lemma cp_max_range : forall i l m, can_arrange_prefix i l m -> ((-1) <= m < i)%Z.
Proof. intros. red in H. destruct H as [? [? [? ?]]]. assumption. Defined.

Lemma cp_hit_or : forall i l m, can_arrange_prefix i l m -> (m = (-1) \/ can_arrange_hit l m).
Proof. intros. red in H. destruct H as [? [? [? ?]]]. assumption. Defined.

Lemma cp_maximal : forall i l m j, can_arrange_prefix i l m ->
  ((0 <= j)%Z /\ (j < i)%Z) -> can_arrange_hit l j -> (j <= m)%Z.
Proof.
  intros i l m j H Hj Hhit.
  red in H. destruct H as [_ [_ [_ Hmax]]].
  apply Hmax with (j := j); assumption.
Defined.

Lemma proof_of_p135_can_arrange_entail_wit_1 : p135_can_arrange_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try (exact H || exact H0 || exact H1 || lia).
  red.
  repeat split; try lia.
Defined.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try (exact H1 || exact H2 || exact H3 || lia).
  red.
  assert (Heq_i: i = arr_size_pre) by lia.
  rewrite Heq_i in H5.
  generalize (cp_range arr_size_pre input_l max H5). intro Hcp_range.
  generalize (cp_max_range arr_size_pre input_l max H5). intro Hcp_max.
  generalize (cp_hit_or arr_size_pre input_l max H5). intro Hcp_hit_or.
  destruct Hcp_hit_or as [Heq | Hhit].
  - left. split; [exact Heq|].
    intros k Hhitk.
    destruct Hhitk as [Hk0 Hk1].
    assert (Hkmax: k <= max).
    { refine (cp_maximal arr_size_pre input_l max k H5 _ (conj Hk0 Hk1)).
      split; lia. }
    rewrite Heq in Hkmax. lia.
  - right. exists max. split; [reflexivity|].
    split; [exact Hhit|].
    intros j Hhitj.
    destruct Hhitj as [Hj0 Hj1].
    assert (Hjmax: j <= max).
    { refine (cp_maximal arr_size_pre input_l max j H5 _ (conj Hj0 Hj1)).
      split; lia. }
    exact Hjmax.
Defined.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try (exact H1 || exact H2 || exact H3 || lia).
  red.
  repeat split; try lia.
  right. red.
  split; try lia.
Defined.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try (exact H1 || exact H2 || exact H3 || lia).
  red.
  repeat split; try lia.
  intros j Hj Hhit.
  assert (0 <= j < i).
  { destruct Hj as [Hja Hjb].
    destruct Hhit as [Hhita Hhitb].
    destruct (Z.eq_dec j i); [subst j; lia|split; lia]. }
  destruct H as [Hle Hlt].
  apply (cp_maximal i input_l max j H6).
  - split; assumption.
  - split; assumption.
Defined.
