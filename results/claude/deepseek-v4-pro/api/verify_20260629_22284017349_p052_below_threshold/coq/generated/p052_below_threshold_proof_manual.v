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
From SimpleC.EE.CAV.verify_20260629_22284017349_p052_below_threshold Require Import p052_below_threshold_goal.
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
  - split_pures.
    dump_pre_spatial; lia.
    dump_pre_spatial; lia.
    dump_pre_spatial.
    intros j [Hj0 Hj1].
    destruct (Z.lt_ge_cases j i).
    { apply H3; lia. }
    { assert (j = i) by lia. subst j. exact H. }
    dump_pre_spatial; assumption.
    dump_pre_spatial; assumption.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - prop_apply IntArray.full_Zlength.
    Intros_p Hlen.
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_52_spec.
      apply conj.
      * intros _. reflexivity.
      * intros _ j [Hj0 Hj1].
        assert (Hi : i = l_size_pre) by lia.
        subst i.
        rewrite Hlen in Hj1.
        apply H2; lia.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - prop_apply IntArray.full_Zlength.
    Intros_p Hlen.
    split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_52_spec.
      apply conj.
      * intros Hall.
        assert (Hi_range : 0 <= i < Zlength input_l) by (rewrite Hlen; lia).
        apply Hall in Hi_range.
        lia.
      * intros Hfalse. discriminate.
Qed.

