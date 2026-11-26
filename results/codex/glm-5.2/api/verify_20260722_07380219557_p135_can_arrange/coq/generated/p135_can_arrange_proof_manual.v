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
From SimpleC.EE.CAV.verify_20260722_07380219557_p135_can_arrange Require Import p135_can_arrange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p135_can_arrange.
Local Open Scope sac.

Lemma proof_of_p135_can_arrange_entail_wit_1 : p135_can_arrange_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial.
    + lia.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + unfold can_arrange_prefix, can_arrange_hit.
      split; [split; lia |].
      split; [split; lia |].
      split; [left; reflexivity |].
      intros j Hj _. lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + unfold can_arrange_prefix.
      match goal with H : can_arrange_prefix ?ii ?ll ?mm |- _ =>
        unfold can_arrange_prefix in H; destruct H as [Hii_range [Hmm_range [Hmm_hit Hmm_all]]] end.
      split; [split; lia |].
      split; [split; lia |].
      split; [right; unfold can_arrange_hit; split; [split; lia | assumption] |].
      intros j Hj _. lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + unfold can_arrange_prefix.
      match goal with H : can_arrange_prefix ?ii ?ll ?mm |- _ =>
        unfold can_arrange_prefix in H; destruct H as [Hii_range [Hmm_range [Hmm_hit Hmm_all]]] end.
      split; [split; lia |].
      split; [split; lia |].
      split; [exact Hmm_hit |].
      intros j Hj Hhit.
      destruct (Z_lt_ge_dec j i) as [Hji | Hji].
      assert (j <= max_v) by (apply Hmm_all; [split; lia | exact Hhit]).
      lia.
      assert (j = i) by lia.
      subst j.
      unfold can_arrange_hit in Hhit.
      destruct Hhit as [_ Hval].
      lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial.
    + assert (Hi : i = arr_size_pre) by lia.
      subst i.
      match goal with H : can_arrange_prefix ?a ?b ?mv |- _ =>
        unfold can_arrange_prefix in H; destruct H as [Ha_range [Hmv_range [Hmv_hit Hmv_all]]] end.
      unfold problem_135_spec.
      destruct (Z.eq_dec max_v (-1)) as [Hmv_eq | Hmv_neq].
      left. split; [exact Hmv_eq |].
      intros k Hhit.
      pose proof Hhit as Hhit_copy.
      unfold can_arrange_hit in Hhit_copy.
      destruct Hhit_copy as [Hk_range _].
      assert (Hk_bound: 0 <= k /\ k < arr_size_pre) by lia.
      specialize (Hmv_all k Hk_bound Hhit).
      lia.
      right. exists max_v. split; [reflexivity |].
      split.
      destruct Hmv_hit as [Hmv1 | Hmv2].
      subst max_v. exfalso. apply Hmv_neq. reflexivity.
      exact Hmv2.
      intros j Hhit.
      pose proof Hhit as Hhit_copy.
      unfold can_arrange_hit in Hhit_copy.
      destruct Hhit_copy as [Hj_range _].
      assert (Hj_bound: 0 <= j /\ j < arr_size_pre) by lia.
      specialize (Hmv_all j Hj_bound Hhit).
      lia.
Qed.
