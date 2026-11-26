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
From SimpleC.EE.CAV.proof_20260623_23533813071_p052_below_threshold Require Import p052_below_threshold_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p052_below_threshold.
Local Open Scope sac.

Lemma proof_of_p052_below_threshold_entail_wit_2 : p052_below_threshold_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; auto.
    intros k [? ?].
    destruct (Z_lt_ge_dec k i).
    + apply H4; lia.
    + assert (k = i) by lia.
      subst k.
      exact H.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  right.
  cbv [andp coq_prop] in *.
  split; [lia |].
  split.
  - unfold problem_52_spec.
    split.
    + intros _. reflexivity.
    + intros _ k Hk.
      rewrite Hlen in Hk.
      assert (i = l_size_pre) by lia.
      subst i.
      apply H3.
      lia.
  - exact H4.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  left.
  cbv [andp coq_prop] in *.
  split; [reflexivity |].
  split.
  - unfold problem_52_spec.
    split.
    + intro Hall.
      exfalso.
      assert (0 <= i < Zlength input_l) by (rewrite Hlen; lia).
      specialize (Hall i H6).
      lia.
    + intro Hfalse.
      discriminate.
  - exact H5.
Qed.
