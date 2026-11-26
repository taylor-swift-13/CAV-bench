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
From SimpleC.EE.CAV.verify_20260615_1458386030_p052_below_threshold Require Import p052_below_threshold_goal.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros j Hj.
      destruct Hj as [Hj_lo Hj_hi].
      assert (j < i \/ j = i) as [Hj_lt | Hj_eq] by lia.
      * apply H4. lia.
      * subst j. exact H.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi : i = l_size_pre) by lia.
  right.
  simpl.
  split.
  - change (1 <> 0). lia.
  - split.
    + unfold problem_52_spec.
      split.
      * intro Htrue. reflexivity.
      * intro Htrue.
        intros j Hj.
        rewrite Hlen in Hj.
        apply H3.
        rewrite Hi.
        lia.
    + exact H4.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  left.
  simpl.
  split.
  - change (0 = 0). reflexivity.
  - split.
    + unfold problem_52_spec.
      split.
      * intro Hall.
        specialize (Hall i).
        assert (0 <= i < Zlength input_l) by (rewrite Hlen; lia).
        specialize (Hall H6).
        lia.
      * intro Hfalse.
        discriminate Hfalse.
    + exact H5.
Qed.
