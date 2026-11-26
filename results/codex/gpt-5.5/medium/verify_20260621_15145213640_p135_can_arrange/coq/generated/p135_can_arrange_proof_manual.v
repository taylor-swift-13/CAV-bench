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
From SimpleC.EE.CAV.verify_20260621_15145213640_p135_can_arrange Require Import p135_can_arrange_goal.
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
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold can_arrange_prefix, can_arrange_hit.
    repeat split; try lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | Hpref : can_arrange_prefix i input_l max |- _ =>
        unfold can_arrange_prefix, can_arrange_hit in Hpref;
        destruct Hpref as [Hrange [Hmax_range [Hmax_hit Hprefix]]]
    end.
    unfold can_arrange_prefix, can_arrange_hit.
    repeat split; try lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | Hpref : can_arrange_prefix i input_l max |- _ =>
        unfold can_arrange_prefix, can_arrange_hit in Hpref;
        destruct Hpref as [Hrange [Hmax_range [Hmax_hit Hprefix]]]
    end.
    unfold can_arrange_prefix, can_arrange_hit.
    repeat split; try lia.
    intros j Hj Hhit.
    assert (j < i \/ j = i) as Hj_cases by lia.
    destruct Hj_cases as [Hlt | Heq].
    + apply Hprefix; try lia.
    + subst j.
      destruct Hhit as [_ Hle].
      lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
  unfold problem_135_spec.
  match goal with
  | Hpref : can_arrange_prefix i input_l max |- _ =>
      unfold can_arrange_prefix in Hpref;
      destruct Hpref as [Hi [Hmax [Hmax_hit Hprefix]]]
  end.
  assert (Hi_len : i = Zlength input_l) by lia.
  subst i.
  destruct Hmax_hit as [Hmax_neg | Hmax_hit].
  + left.
    split; auto.
    intros k Hhit.
    assert (Hhit_copy : can_arrange_hit input_l k) by exact Hhit.
    unfold can_arrange_hit in Hhit_copy.
    assert (Hk_bounds : 0 <= k < Zlength input_l) by lia.
    specialize (Hprefix k Hk_bounds Hhit).
    lia.
  + right.
    exists max.
    unfold can_arrange_hit in Hmax_hit.
    repeat split; auto; try lia.
    intros j Hhit.
    assert (Hhit_copy : can_arrange_hit input_l j) by exact Hhit.
    unfold can_arrange_hit in Hhit_copy.
    apply Hprefix; try lia; auto.
Qed.
