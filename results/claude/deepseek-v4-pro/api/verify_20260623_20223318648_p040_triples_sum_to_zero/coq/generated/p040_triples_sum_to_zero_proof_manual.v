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
From SimpleC.EE.CAV.verify_20260623_20223318648_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p040_triples_sum_to_zero.
Local Open Scope sac.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_6 : p040_triples_sum_to_zero_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold triple_sum_int_range in H3.
    assert (Hij: 0 <= i < j) by lia.
    assert (Hjk: j < k) by lia.
    specialize (H3 i j k Hij Hjk H).
    destruct H3 as [_ [Hlo Hhi]].
    exact Hhi.
  - dump_pre_spatial.
    unfold triple_sum_int_range in H3.
    assert (Hij: 0 <= i < j) by lia.
    assert (Hjk: j < k) by lia.
    specialize (H3 i j k Hij Hjk H).
    destruct H3 as [_ [Hlo Hhi]].
    exact Hlo.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold triple_sum_int_range in H3.
    assert (Hij: 0 <= i < j) by lia.
    assert (Hjk: j < k) by lia.
    specialize (H3 i j k Hij Hjk H).
    destruct H3 as [[Hlo12 Hhi12] _].
    exact Hhi12.
  - dump_pre_spatial.
    unfold triple_sum_int_range in H3.
    assert (Hij: 0 <= i < j) by lia.
    assert (Hjk: j < k) by lia.
    specialize (H3 i j k Hij Hjk H).
    destruct H3 as [[Hlo12 Hhi12] _].
    exact Hlo12.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    1: { dump_pre_spatial. exact H. }
    2: { dump_pre_spatial. exact H0. }
    3: { dump_pre_spatial. exact H1. }
    4: { dump_pre_spatial. exact H2. }
    5: { dump_pre_spatial. lia. }
    6: { dump_pre_spatial. lia. }
    7: { dump_pre_spatial. unfold scanned_i. intros p q r Hpq Hqr Hrn Hpi. lia. }
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_2 : p040_triples_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    1: { dump_pre_spatial. exact H. }
    2: { dump_pre_spatial. exact H0. }
    3: { dump_pre_spatial. exact H1. }
    4: { dump_pre_spatial. exact H2. }
    5: { dump_pre_spatial. lia. }
    6: { dump_pre_spatial. lia. }
    7: { dump_pre_spatial. lia. }
    8: { dump_pre_spatial. lia. }
    9: { dump_pre_spatial.
      unfold scanned_j.
      split.
      * exact H8.
      * intros q r Hiq Hqr Hrn Hqj.
        unfold scanned_i in H8.
        apply (H8 i q r); lia. }
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    1: { dump_pre_spatial. exact H. }
    2: { dump_pre_spatial. exact H0. }
    3: { dump_pre_spatial. exact H1. }
    4: { dump_pre_spatial. exact H2. }
    5: { dump_pre_spatial. lia. }
    6: { dump_pre_spatial. lia. }
    7: { dump_pre_spatial. lia. }
    8: { dump_pre_spatial. lia. }
    9: { dump_pre_spatial. lia. }
    10: { dump_pre_spatial. lia. }
    11: { dump_pre_spatial.
      unfold scanned_k.
      split.
      * exact H9.
      * intros r Hjr Hrk. lia. }
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_4 : p040_triples_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    1: { dump_pre_spatial. exact H. }
    2: { dump_pre_spatial. exact H0. }
    3: { dump_pre_spatial. exact H1. }
    4: { dump_pre_spatial. exact H2. }
    5: { dump_pre_spatial. lia. }
    6: { dump_pre_spatial. lia. }
    7: { dump_pre_spatial. lia. }
    8: { dump_pre_spatial. lia. }
    9: { dump_pre_spatial. lia. }
    10: { dump_pre_spatial.
      unfold scanned_j.
      unfold scanned_k in H11.
      destruct H11 as [Hscanned_j Hscanned_k].
      split.
      * exact Hscanned_j.
      * intros q r Hiq Hqr Hrn Hqj.
        destruct (Z_lt_ge_dec r k).
        -- apply (Hscanned_k r); lia.
        -- assert (r = k) by lia. subst r. unfold triple_sum_zero.
           intro Hsum. apply (Hscanned_k k); try lia. exact Hsum. }
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    1: { dump_pre_spatial. exact H. }
    2: { dump_pre_spatial. exact H0. }
    3: { dump_pre_spatial. exact H1. }
    4: { dump_pre_spatial. exact H2. }
    5: { dump_pre_spatial. lia. }
    6: { dump_pre_spatial. lia. }
    7: { dump_pre_spatial. lia. }
    8: { dump_pre_spatial. lia. }
    9: { dump_pre_spatial. lia. }
    10: { dump_pre_spatial. lia. }
    11: { dump_pre_spatial.
      unfold scanned_k.
      unfold scanned_k in H11.
      destruct H11 as [Hscanned_j Hscanned_k].
      split.
      * exact Hscanned_j.
      * intros r Hjr Hrk.
        destruct (Z_lt_ge_dec r (k + 1)).
        -- assert (r <= k) by lia.
           destruct (Z_lt_ge_dec r k).
           ++ apply (Hscanned_k r); lia.
           ++ assert (r = k) by lia. subst r. unfold triple_sum_zero.
              intro Hsum.
              rewrite Hsum in H.
              lia.
        -- lia. }
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_6 : p040_triples_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    1: { dump_pre_spatial. exact H. }
    2: { dump_pre_spatial. exact H0. }
    3: { dump_pre_spatial. exact H1. }
    4: { dump_pre_spatial. exact H2. }
    5: { dump_pre_spatial. lia. }
    6: { dump_pre_spatial. lia. }
    7: { dump_pre_spatial. lia. }
    8: { dump_pre_spatial.
      unfold scanned_i.
      unfold scanned_j in H8.
      destruct H8 as [Hscanned_i Hscanned_j].
      intros p q r Hpq Hqr Hrn Hpi.
      destruct (Z_lt_ge_dec p i).
      * apply (Hscanned_i p q r); lia.
      * assert (p = i) by lia. subst p. apply (Hscanned_j q r); lia. }
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_1 : p040_triples_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  split_pures.
  - split_pure_spatial.
    + cancel (IntArray.full l_pre l_size_pre input_l).
    + right.
      split; [lia |].
      unfold problem_40_spec.
      split.
      * intros [i0 [j0 [k0 [Hij [Hik [Hjk [Hi_range [Hj_range [Hk_range Hsum]]]]]]]]].
        unfold scanned_i in H6.
        specialize (H6 i0 j0 k0).
        exfalso. apply H6; try lia.
        unfold triple_sum_zero. rewrite Hsum. reflexivity.
      * intro Htrue. discriminate Htrue.
  - split_pure_spatial.
    + cancel (IntArray.full l_pre l_size_pre input_l).
    + left.
      split; [lia |].
      unfold problem_40_spec.
      split.
      * intros _. reflexivity.
      * intro Hfalse. discriminate Hfalse.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_2 : p040_triples_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  split_pures.
  - split_pure_spatial.
    + cancel (IntArray.full l_pre l_size_pre input_l).
    + left.
      split; [lia |].
      unfold problem_40_spec.
      split.
      * intros _. reflexivity.
      * intro Hfalse. discriminate Hfalse.
  - split_pure_spatial.
    + cancel (IntArray.full l_pre l_size_pre input_l).
    + right.
      split; [lia |].
      unfold problem_40_spec.
      split.
      * intros _. reflexivity.
      * intro Hfalse. discriminate Hfalse.
  - split_pure_spatial.
    + cancel (IntArray.full l_pre l_size_pre input_l).
    + exists i, j, k.
      all: try lia.
      exact H.
Qed.
