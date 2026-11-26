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
From SimpleC.EE.CAV.verify_20260618_2016337893_p135_can_arrange Require Import p135_can_arrange_goal.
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
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit.
      split; [lia|].
      split; [lia|].
      split.
      * left; reflexivity.
      * intros j Hj _. lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hprefix : can_arrange_prefix _ _ _ |- _ =>
          unfold can_arrange_prefix, can_arrange_hit in Hprefix;
          destruct Hprefix as (Hi_bound & Hmax_bound & Hmax_case & Hmax_spec)
      end.
      unfold can_arrange_prefix, can_arrange_hit.
      split; [lia|].
      split; [lia|].
      split.
      * right. split; lia.
      * intros j Hj Hjhit. lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hprefix : can_arrange_prefix _ _ _ |- _ =>
          unfold can_arrange_prefix, can_arrange_hit in Hprefix;
          destruct Hprefix as (Hi_bound & Hmax_bound & Hmax_case & Hmax_spec)
      end.
      unfold can_arrange_prefix, can_arrange_hit.
      split; [lia|].
      split; [lia|].
      split.
      * exact Hmax_case.
      * intros j Hj Hjhit.
        assert (j < i \/ j = i) as Hj_cases by lia.
        destruct Hj_cases as [Hlt | Heq].
        -- apply Hmax_spec; try assumption; lia.
        -- subst j. lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    match goal with
    | Hprefix : can_arrange_prefix _ _ _ |- _ =>
        unfold can_arrange_prefix, can_arrange_hit in Hprefix;
        destruct Hprefix as (Hi_bound & Hmax_bound & Hmax_case & Hmax_spec)
    end.
    unfold problem_135_spec, can_arrange_hit in *.
    assert (Hi_eq : i = arr_size_pre) by lia.
    subst i.
    destruct Hmax_case as [Hmax_neg | Hmax_hit].
    + left. split; [assumption|].
      intros k Hhit.
      specialize (Hmax_spec k).
      lia.
    + right.
      exists max.
      split; [reflexivity|].
      split; [assumption|].
      intros j Hjhit.
      specialize (Hmax_spec j).
      lia.
Qed.
