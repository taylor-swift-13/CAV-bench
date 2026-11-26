Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_1515572969_p114_minSubArraySum Require Import p114_minSubArraySum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p114_minSubArraySum.
Require Import SimpleC.EE.CAV.verify_20260616_1515572969_p114_minSubArraySum.p114_minSubArraySum_lib.
Local Open Scope sac.

Lemma proof_of_p114_minSubArraySum_safety_wit_5 : p114_minSubArraySum_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial.
  - destruct H4 as [_ [Hadd _]].
    destruct (Hadd i ltac:(lia)) as [_ Hhigh].
    subst current.
    unfold LLONG_MAX in Hhigh.
    exact Hhigh.
  - destruct H4 as [_ [Hadd _]].
    destruct (Hadd i ltac:(lia)) as [Hlow _].
    subst current.
    unfold LLONG_MIN in Hlow.
    exact Hlow.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_1 : p114_minSubArraySum_entail_wit_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_4_1 : p114_minSubArraySum_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      subst current.
      symmetry.
      apply min_suffix_prefix_step_neg; lia.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_4_2 : p114_minSubArraySum_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      subst current.
      symmetry.
      apply min_suffix_prefix_step_nonneg; lia.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_5_1 : p114_minSubArraySum_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      subst min current.
      symmetry.
      apply min_subarray_prefix_step_lt; lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_5_2 : p114_minSubArraySum_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      subst min current.
      symmetry.
      apply min_subarray_prefix_step_ge; lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_7 : p114_minSubArraySum_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      assert (i = nums_size_pre) by lia.
      subst i.
      exact H7.
    + dump_pre_spatial.
      assert (i = nums_size_pre) by lia.
      subst i.
      exact H8.
Qed.

Lemma proof_of_p114_minSubArraySum_return_wit_1 : p114_minSubArraySum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst min.
    rewrite H1.
    apply problem_114_spec_from_min_subarray_prefix.
    exact H2.
Qed.
