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
From SimpleC.EE.CAV.verify_20260623_05563930975_p052_below_threshold Require Import p052_below_threshold_goal.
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
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. symmetry. exact Hlen.
    + dump_pre_spatial. intros k [Hk1 Hk2]. lia.
Qed.

Lemma proof_of_p052_below_threshold_entail_wit_2 : p052_below_threshold_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k [Hk1 Hk2].
      destruct (Z_lt_dec k i) as [Hki | Hki].
      * apply H6. split; [exact Hk1 | exact Hki].
      * assert (k = i) by lia. subst k. assumption.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_52_spec.
      assert (Hi : i = l_size_pre) by lia.
      assert (Hlen : l_size_pre = Zlength input_l) by assumption.
      rewrite Hlen in Hi.
      split.
      * intros _. reflexivity.
      * intros _.
        intros j [Hj1 Hj2].
        apply H5. split; [exact Hj1 | rewrite Hi; exact Hj2].
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_52_spec.
      assert (Hlen : l_size_pre = Zlength input_l) by assumption.
      assert (Hirange : 0 <= i < Zlength input_l).
      { split; [assumption | rewrite <- Hlen; assumption]. }
      split.
      * intros Hall.
        assert (Hcontr : Znth i input_l 0 < t_pre).
        { apply (Hall i). exact Hirange. }
        lia.
      * intros Habs. discriminate.
Qed.

