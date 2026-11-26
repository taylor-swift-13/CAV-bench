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
From SimpleC.EE.CAV.verify_20260625_11564316873_p052_below_threshold Require Import p052_below_threshold_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p052_below_threshold.
Local Open Scope sac.

Lemma proof_of_p052_below_threshold_entail_wit_1 : p052_below_threshold_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia.
Qed.

Lemma proof_of_p052_below_threshold_entail_wit_2 : p052_below_threshold_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia.
    intros j Hj.
    destruct (Z.eq_dec j i) as [Heq | Hneq].
    + subst j.
      assumption.
    + apply H6.
      lia.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial.
    + lia.
    + unfold problem_52_spec.
      split; intro Hspec.
      * reflexivity.
      * intros j Hj.
        apply H5.
        lia.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial.
    + reflexivity.
    + unfold problem_52_spec.
      split; intro Hspec.
      * exfalso.
        pose proof (Hspec i) as Hi.
        assert (0 <= i < Zlength input_l) by lia.
        specialize (Hi H7).
        lia.
      * discriminate Hspec.
Qed.
