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
From SimpleC.EE.CAV.verify_20260613_12345021101_p135_can_arrange Require Import p135_can_arrange_goal.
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
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | exact H0].
  apply coq_prop_andp_right; [ | exact H1].
  apply coq_prop_andp_right; [ | exact H2].
  apply coq_prop_andp_right.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold can_arrange_prefix, can_arrange_hit.
    repeat split; lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | exact H4].
  apply coq_prop_andp_right; [ | exact H5].
  apply coq_prop_andp_right; [ | exact H6].
  apply coq_prop_andp_right.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold can_arrange_prefix, can_arrange_hit in *.
    destruct H7 as [H7a [H7b [H7c H7d]]].
    repeat split; lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | lia].
  apply coq_prop_andp_right; [ | exact H4].
  apply coq_prop_andp_right; [ | exact H5].
  apply coq_prop_andp_right; [ | exact H6].
  apply coq_prop_andp_right.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold can_arrange_prefix, can_arrange_hit in *.
    destruct H7 as [H7a [H7b [H7c H7d]]].
    repeat split; try lia.
    intros j Hj Hhit.
    destruct (Z.eq_dec j i) as [Hji | Hji].
    + subst j. lia.
    + assert (0 <= j < i) by lia.
      apply H7d in Hhit; lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  apply coq_prop_andp_right.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold can_arrange_prefix, can_arrange_hit, problem_135_spec in *.
    destruct H6 as [H6a [H6b [H6c H6d]]].
    assert (Hi : i = arr_size_pre) by lia.
    subst i.
    destruct H6c as [Hmaxm1 | Hmaxhit].
    + left. split.
      * exact Hmaxm1.
      * intro k. intro Hhit.
        assert (Hk : 0 <= k < arr_size_pre) by (unfold can_arrange_hit in Hhit; lia).
        specialize (H6d k Hk Hhit).
        rewrite Hmaxm1 in H6d.
        lia.
    + right. exists max.
      split; [reflexivity |].
      split; [exact Hmaxhit |].
      intros j Hj.
      assert (Hj' : 0 <= j < arr_size_pre) by (unfold can_arrange_hit in Hj; lia).
      specialize (H6d j Hj' Hj).
      lia.
Qed.
