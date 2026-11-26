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
From SimpleC.EE.CAV.verify_20260627_06082717012_p130_tri Require Import p130_tri_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p130_tri.
From SimpleC.EE.CAV.verify_20260627_06082717012_p130_tri Require Import p130_tri_lib.
Local Open Scope sac.

Lemma proof_of_p130_tri_safety_wit_14 : p130_tri_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold tri_seq_int_range in H5.
    destruct H5 as [_ Htri].
    specialize (Htri i).
    assert (Hrng : 2 <= i <= n_pre) by lia.
    apply Htri in Hrng.
    destruct Hrng as [Hlo _].
    destruct Hlo as [_ Hhi].
    exact Hhi.
  - dump_pre_spatial.
    unfold tri_seq_int_range in H5.
    destruct H5 as [_ Htri].
    specialize (Htri i).
    assert (Hrng : 2 <= i <= n_pre) by lia.
    apply Htri in Hrng.
    destruct Hrng as [Hlo _].
    destruct Hlo as [Hlo _].
    exact Hlo.
Qed.

Lemma proof_of_p130_tri_safety_wit_18 : p130_tri_safety_wit_18.
Proof.
  pre_process.
  assert (Hnth1 : Znth (i - 1 - 0) (sublist 0 i output_l) 0 = tri (i - 1)).
  { rewrite H9. rewrite Znth_sublist0 by lia.
    replace (i - 1 - 0) with (i - 1) by lia.
    apply tri_sequence_Znth. lia. }
  assert (Hnth2 : Znth (i - 2 - 0) (sublist 0 i output_l) 0 = tri (i - 2)).
  { rewrite H9. rewrite Znth_sublist0 by lia.
    replace (i - 2 - 0) with (i - 2) by lia.
    apply tri_sequence_Znth. lia. }
  rewrite Hnth1, Hnth2.
  split_pures.
  - dump_pre_spatial.
    unfold tri_seq_int_range in H5.
    destruct H5 as [_ Htri].
    specialize (Htri i).
    assert (Hrng : 2 <= i <= n_pre) by lia.
    apply Htri in Hrng.
    destruct Hrng as [_ Hhi].
    destruct Hhi as [_ Hhi_max].
    exact Hhi_max.
  - dump_pre_spatial.
    unfold tri_seq_int_range in H5.
    destruct H5 as [_ Htri].
    specialize (Htri i).
    assert (Hrng : 2 <= i <= n_pre) by lia.
    apply Htri in Hrng.
    destruct Hrng as [_ Hhi].
    destruct Hhi as [Hhi_min _].
    exact Hhi_min.
Qed.

Lemma proof_of_p130_tri_safety_wit_21 : p130_tri_safety_wit_21.
Proof.
  pre_process.
  assert (Hnth1 : Znth (i - 1 - 0) (sublist 0 i output_l) 0 = tri (i - 1)).
  { rewrite H9. rewrite Znth_sublist0 by lia.
    replace (i - 1 - 0) with (i - 1) by lia.
    apply tri_sequence_Znth. lia. }
  assert (Hnth2 : Znth (i - 2 - 0) (sublist 0 i output_l) 0 = tri (i - 2)).
  { rewrite H9. rewrite Znth_sublist0 by lia.
    replace (i - 2 - 0) with (i - 2) by lia.
    apply tri_sequence_Znth. lia. }
  rewrite Hnth1, Hnth2.
  split_pures.
  - dump_pre_spatial.
    unfold tri_seq_int_range in H5.
    destruct H5 as [_ Htri].
    specialize (Htri i).
    assert (Hrng : 2 <= i <= n_pre) by lia.
    apply Htri in Hrng.
    destruct Hrng as [_ Hhi].
    destruct Hhi as [Hhi_min Hhi_max].
    assert (0 <= Z.quot (i + 1) 2) by (apply Z.quot_pos; lia).
    assert (0 <= tri (i - 1)) by (apply tri_nonneg; lia).
    assert (0 <= tri (i - 2)) by (apply tri_nonneg; lia).
    lia.
  - dump_pre_spatial.
    assert (0 <= tri (i - 1)) by (apply tri_nonneg; lia).
    assert (0 <= tri (i - 2)) by (apply tri_nonneg; lia).
    lia.
Qed.

Lemma proof_of_p130_tri_safety_wit_22 : p130_tri_safety_wit_22.
Proof.
  pre_process.
  assert (Hnth1 : Znth (i - 1 - 0) (sublist 0 i output_l) 0 = tri (i - 1)).
  { rewrite H9. rewrite Znth_sublist0 by lia.
    replace (i - 1 - 0) with (i - 1) by lia.
    apply tri_sequence_Znth. lia. }
  assert (Hnth2 : Znth (i - 2 - 0) (sublist 0 i output_l) 0 = tri (i - 2)).
  { rewrite H9. rewrite Znth_sublist0 by lia.
    replace (i - 2 - 0) with (i - 2) by lia.
    apply tri_sequence_Znth. lia. }
  rewrite Hnth1, Hnth2.
  split_pures.
  - dump_pre_spatial.
    unfold tri_seq_int_range in H5.
    destruct H5 as [_ Htri].
    specialize (Htri i).
    assert (Hrng : 2 <= i <= n_pre) by lia.
    apply Htri in Hrng.
    destruct Hrng as [_ Hhi].
    destruct Hhi as [Hhi_min Hhi_max].
    assert (0 <= Z.quot (i + 1) 2) by (apply Z.quot_pos; lia).
    assert (0 <= tri (i - 1)) by (apply tri_nonneg; lia).
    assert (0 <= tri (i - 2)) by (apply tri_nonneg; lia).
    lia.
  - dump_pre_spatial.
    assert (0 <= tri (i - 1)) by (apply tri_nonneg; lia).
    assert (0 <= tri (i - 2)) by (apply tri_nonneg; lia).
    lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_1 : p130_tri_entail_wit_1.
Proof.
  pre_process.
  Exists (tri_sequence n_pre).
  assert (Hfirst2 : sublist 0 2 (tri_sequence n_pre) = 1 :: 3 :: nil)
    by (apply tri_sequence_first2; lia).
  rewrite Hfirst2.
  rewrite IntArray.seg_unfold.
  rewrite IntArray.seg_single.
  entailer!.
  - rewrite tri_sequence_length by lia. lia.
  - rewrite H2. exact H6.
Qed.

Lemma proof_of_p130_tri_entail_wit_2_1 : p130_tri_entail_wit_2_1.
Proof.
  pre_process.
  Exists (tri_sequence n_pre).
  assert (Heven : Z.even i = true).
  { change (i % 2) with (Z.rem i 2) in H.
    rewrite <- Z.rem_mod_nonneg in H by lia.
    pose proof (Zmod_even i) as Hm. rewrite H in Hm. destruct (Z.even i); lia. }
  assert (Htri : tri i = 1 + i ÷ 2).
  { apply tri_even; [lia | exact Heven]. }
  assert (Heq : sublist 0 i output_l_2 ++ (1 + i ÷ 2 :: nil) = sublist 0 (i + 1) (tri_sequence n_pre)).
  { rewrite H9. rewrite <- Htri. apply tri_sequence_prefix_app. lia. }
  rewrite Heq.
  entailer!.
  - rewrite tri_sequence_length by lia. lia.
  - exact H5.
Qed.

Lemma proof_of_p130_tri_entail_wit_2_2 : p130_tri_entail_wit_2_2.
Proof. Admitted.

Lemma proof_of_p130_tri_return_wit_1 : p130_tri_return_wit_1.
Proof. Admitted.

Lemma proof_of_p130_tri_return_wit_2 : p130_tri_return_wit_2.
Proof. Admitted.
