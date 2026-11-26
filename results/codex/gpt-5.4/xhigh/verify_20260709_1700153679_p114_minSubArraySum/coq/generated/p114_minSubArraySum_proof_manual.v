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
From SimpleC.EE.CAV.verify_20260709_1700153679_p114_minSubArraySum Require Import p114_minSubArraySum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p114_minSubArraySum.
Require Import SimpleC.EE.CAV.verify_20260709_1700153679_p114_minSubArraySum.p114_minSubArraySum_lib.
Local Open Scope sac.

Lemma proof_of_p114_minSubArraySum_entail_wit_1 : p114_minSubArraySum_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption;
      try (unfold min_suffix_prefix; reflexivity);
      try (apply MinSuffixSumPrefix_single; lia);
      try (apply MinSubarraySumPrefix_single; lia).
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_3 : p114_minSubArraySum_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption.
    + unfold kadane_int64_range, list_int64_range in H8.
      destruct H8 as [_ [Hrange _]].
      specialize (Hrange i ltac:(rewrite H2; lia)).
      rewrite <- H5 in Hrange.
      destruct Hrange as [Hrange_low Hrange_high].
      exact Hrange_low.
    + unfold kadane_int64_range, list_int64_range in H8.
      destruct H8 as [_ [Hrange _]].
      specialize (Hrange i ltac:(rewrite H2; lia)).
      rewrite <- H5 in Hrange.
      destruct Hrange as [Hrange_low Hrange_high].
      exact Hrange_high.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_4_1 : p114_minSubArraySum_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption.
    + apply min_suffix_prefix_step_neg_eq with (cur := current).
      * lia.
      * rewrite H3. lia.
      * exact H6.
      * exact H0.
    + apply MinSuffixSumPrefix_step_neg with (cur := current).
      * lia.
      * rewrite H3. lia.
      * exact H0.
      * exact H9.
    + eapply MinSubarraySumPrefix_step_new.
      * exact H10.
      * apply MinSuffixSumPrefix_step_neg with (cur := current).
        -- lia.
        -- rewrite H3. lia.
        -- exact H0.
        -- exact H9.
      * lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_4_2 : p114_minSubArraySum_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption.
    + apply min_suffix_prefix_step_nonneg_eq with (cur := current).
      * lia.
      * rewrite H3. lia.
      * exact H6.
      * lia.
    + apply MinSuffixSumPrefix_step_nonneg with (cur := current).
      * lia.
      * rewrite H3. lia.
      * lia.
      * exact H9.
    + eapply MinSubarraySumPrefix_step_new.
      * exact H10.
      * apply MinSuffixSumPrefix_step_nonneg with (cur := current).
        -- lia.
        -- rewrite H3. lia.
        -- lia.
        -- exact H9.
      * lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_4_3 : p114_minSubArraySum_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption.
    + apply min_suffix_prefix_step_nonneg_eq with (cur := current).
      * lia.
      * rewrite H3. lia.
      * exact H6.
      * lia.
    + apply MinSuffixSumPrefix_step_nonneg with (cur := current).
      * lia.
      * rewrite H3. lia.
      * lia.
      * exact H9.
    + eapply MinSubarraySumPrefix_step_keep.
      * exact H10.
      * apply MinSuffixSumPrefix_step_nonneg with (cur := current).
        -- lia.
        -- rewrite H3. lia.
        -- lia.
        -- exact H9.
      * lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_4_4 : p114_minSubArraySum_entail_wit_4_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption.
    + apply min_suffix_prefix_step_neg_eq with (cur := current).
      * lia.
      * rewrite H3. lia.
      * exact H6.
      * exact H0.
    + apply MinSuffixSumPrefix_step_neg with (cur := current).
      * lia.
      * rewrite H3. lia.
      * exact H0.
      * exact H9.
    + eapply MinSubarraySumPrefix_step_keep.
      * exact H10.
      * apply MinSuffixSumPrefix_step_neg with (cur := current).
        -- lia.
        -- rewrite H3. lia.
        -- exact H0.
        -- exact H9.
      * lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_5 : p114_minSubArraySum_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try (assert (i = nums_size_pre) by lia; subst i; assumption).
Qed.

Lemma proof_of_p114_minSubArraySum_return_wit_1 : p114_minSubArraySum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    dump_pre_spatial.
    apply MinSubarraySumPrefix_problem_114_spec.
    rewrite H1.
    exact H4.
Qed.
