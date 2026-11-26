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
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From SimpleC.EE.CAV.verify_20260627_1848085011_p158_find_max Require Import p158_find_max_goal.
From SimpleC.EE.CAV.verify_20260627_1848085011_p158_find_max Require Import p158_find_max_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p158_find_max.
Local Open Scope sac.

Lemma proof_of_find_max_safety_wit_27_split_goal_1 : find_max_safety_wit_27_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_safety_wit_27_split_goal_2 : find_max_safety_wit_27_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_safety_wit_27 : find_max_safety_wit_27.
Proof.
  left. pre_process_default.
  pose proof (PreH23) as Hcs. unfold count_scan_state_158 in Hcs.
  destruct Hcs as [_ [_ [_ Hunq]]]. rewrite Hunq.
  assert (Hnn : 0 <= Z.of_nat (count_unique_chars (string_of_list_z_158 (firstn (Z.to_nat j) (row_payload_z_158 (Znth i rows nil)))))) by apply Nat2Z.is_nonneg.
  pose proof (PreH7) as Hwf. unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hwf']. specialize (Hwf' i (conj PreH9 PreH10)). hnf in Hwf'.
  destruct Hwf' as [_ [_ [_ [Hforall _]]]].
  assert (Hbound : Z.of_nat (count_unique_chars (string_of_list_z_158 (firstn (Z.to_nat j) (row_payload_z_158 (Znth i rows nil))))) <= 128).
  { apply Hforall. split. exact PreH3. lia. }
  entailer!.
  all: lia.
Qed.

Lemma proof_of_find_max_entail_wit_1_split_goal_1 : find_max_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Proof.
  right. intros.
  entailer!.
  all: try (dump_pre_spatial; simpl; lia); try reflexivity; try lia.
Qed.

Lemma proof_of_find_max_entail_wit_2_split_goal_1 : find_max_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_2_split_goal_2 : find_max_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof.
  pre_process_default.
  Exists (seen_l_2 ++ 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg ( &( "seen" ) ) 0 (k + 1) (seen_l_2 ++ 0 :: nil)).
    cancel (IntArray.undef_seg ( &( "seen" ) ) (k + 1) 128).
  - split_pures.
    all: try dump_pre_spatial; try lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. intros c0 Hc0.
      destruct (Z_lt_ge_dec c0 k).
      * rewrite app_Znth1 by lia. apply PreH17. lia.
      * assert (c0 = k) by lia. subst c0.
        rewrite app_Znth2 by lia. rewrite PreH16. rewrite Z.sub_diag. simpl. reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof.
  pre_process_default.
  Exists seen_l_2.
  sep_apply (IntArray.seg_to_full ( &( "seen" ) ) 0 128 seen_l_2).
  replace ( &( "seen" ) + 0 * sizeof ( INT )) with ( &( "seen" ) ) by lia.
  replace (128 - 0) with 128 by lia.
  split_pure_spatial.
  - cancel (IntArray.full ( &( "seen" ) ) 128 seen_l_2).
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
  - split_pures; try dump_pre_spatial; try lia.
    + intros c Hc. specialize (PreH17 c Hc). lia.
Qed.

Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof.
  pre_process_default.
  Exists seen_l_2.
  split_pure_spatial.
  - cancel (IntArray.full ( &( "seen" ) ) 128 seen_l_2).
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
  - split_pures; try dump_pre_spatial; try lia.
    + apply best_prefix_state_158_initial.
Qed.

Lemma proof_of_find_max_entail_wit_5_split_goal_1 : find_max_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof.
  pre_process_default.
  Exists seen_l_2.
  split_pure_spatial.
  - cancel (IntArray.full ( &( "seen" ) ) 128 seen_l_2).
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
  - split_pures; try dump_pre_spatial; try lia.
    + apply reset_prefix_state_158_initial. assumption.
Qed.

Lemma proof_of_find_max_entail_wit_6_split_goal_1 : find_max_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof.
  pre_process_default.
  Exists (replace_Znth k 0 seen_l_2).
  split_pure_spatial.
  - cancel (IntArray.full ( &( "seen" ) ) 128 (replace_Znth k 0 seen_l_2)).
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
  - split_pures; try dump_pre_spatial; try lia.
    + apply reset_prefix_state_158_step; assumption.
Qed.

Lemma proof_of_find_max_entail_wit_7_split_goal_spatial : find_max_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Proof.
  pre_process_default.
  Exists (zeros 128).
  split_pure_spatial.
  - cancel (IntArray.full ( &( "seen" ) ) 128 (zeros 128)).
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
  - split_pures; try dump_pre_spatial; try lia.
    + symmetry. apply reset_prefix_state_158_full_zero; assumption.
Qed.

Lemma proof_of_find_max_entail_wit_8_split_goal_1 : find_max_entail_wit_8_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_8_split_goal_2 : find_max_entail_wit_8_split_goal_2.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_8_split_goal_spatial : find_max_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i words_pre i words_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr0.
    Exists row_ptr0.
    unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
    entailer!.
    all: try (split_pures; all: dump_pre_spatial; try lia; try assumption).
Qed.

Lemma proof_of_find_max_entail_wit_9_split_goal_1 : find_max_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9 : find_max_entail_wit_9.
Proof.
  pre_process_default. Exists row_ptr.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia.
Qed.

Lemma proof_of_find_max_entail_wit_10_split_goal_1 : find_max_entail_wit_10_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_10_split_goal_2 : find_max_entail_wit_10_split_goal_2.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_10_split_goal_3 : find_max_entail_wit_10_split_goal_3.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_10_split_goal_4 : find_max_entail_wit_10_split_goal_4.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_10_split_goal_5 : find_max_entail_wit_10_split_goal_5.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_10_split_goal_spatial : find_max_entail_wit_10_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_10 : find_max_entail_wit_10.
Proof.
  pre_process_default. Exists row_ptr.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_find_max_entail_wit_11_split_goal_1 : find_max_entail_wit_11_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_11_split_goal_2 : find_max_entail_wit_11_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Proof.
  pre_process_default. Exists (zeros 128).
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + apply count_scan_state_158_initial.
Qed.

Lemma proof_of_find_max_entail_wit_12_1_split_goal_1 : find_max_entail_wit_12_1_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_12_1_split_goal_2 : find_max_entail_wit_12_1_split_goal_2.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_12_1_split_goal_3 : find_max_entail_wit_12_1_split_goal_3.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_12_1_split_goal_4 : find_max_entail_wit_12_1_split_goal_4.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_12_1 : find_max_entail_wit_12_1.
Proof.
  pre_process_default.
  Exists (replace_Znth ch 1 seen_l_2).
  split_pure_spatial.
  - cancel (IntArray.full ( &( "seen" ) ) 128 (replace_Znth ch 1 seen_l_2)).
    cancel (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows).
    cancel (data_at (words_pre + (i * sizeof ( I8* ))) row_ptr).
    cancel (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + pose proof (PreH7) as Hwf. wf_extract i Hwf.
      destruct Hwf as [_ [Hvalid _]].
      apply (count_scan_state_158_step_new (Znth i rows nil) j seen_l_2 unique ch).
      * exact Hvalid.
      * exact PreH23.
      * unfold string_length in *. lia.
      * assumption.
      * unfold Znth. simpl. lia.
      * exact PreH1.
Qed.

Lemma proof_of_find_max_entail_wit_12_2_split_goal_1 : find_max_entail_wit_12_2_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_12_2_split_goal_2 : find_max_entail_wit_12_2_split_goal_2.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_12_2_split_goal_3 : find_max_entail_wit_12_2_split_goal_3.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_12_2_split_goal_4 : find_max_entail_wit_12_2_split_goal_4.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_12_2 : find_max_entail_wit_12_2.
Proof.
  pre_process_default.
  Exists seen_l_2.
  split_pure_spatial.
  - cancel (IntArray.full ( &( "seen" ) ) 128 seen_l_2).
    cancel (CharPtrArray2.missing_i words_pre words_size_pre i row_ptr rows).
    cancel (data_at (words_pre + (i * sizeof ( I8* ))) row_ptr).
    cancel (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + pose proof (PreH7) as Hwf. wf_extract i Hwf.
      destruct Hwf as [_ [Hvalid _]].
      apply (count_scan_state_158_step_seen (Znth i rows nil) j seen_l_2 unique ch).
      * exact Hvalid.
      * exact PreH23.
      * unfold string_length in *. lia.
      * assumption.
      * unfold Znth. simpl. lia.
      * exact PreH1.
Qed.

Lemma proof_of_find_max_entail_wit_13_split_goal_1 : find_max_entail_wit_13_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_13_split_goal_2 : find_max_entail_wit_13_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13 : find_max_entail_wit_13.
Proof.
  pre_process_default. Exists seen_l_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + symmetry. apply count_scan_state_158_complete. exact PreH23.
Qed.

Lemma proof_of_find_max_entail_wit_14 : find_max_entail_wit_14.
Proof.
  pre_process_default.
  Exists seen_l_2. Exists row_ptr.
  split_pure_spatial.
  - unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
    pose proof (CharPtrArray2.missing_i_merge_to_full
      words_pre i words_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr in Hmerge.
    sep_apply Hmerge; try lia. rewrite replace_Znth_Znth by lia.
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
    cancel (IntArray.full ( &( "seen" ) ) 128 seen_l_2).
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + apply best_prefix_state_158_step_update_strict; try assumption; try lia.
      subst unique. reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_16_split_goal_1 : find_max_entail_wit_16_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_16_split_goal_2 : find_max_entail_wit_16_split_goal_2.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_16_split_goal_spatial : find_max_entail_wit_16_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_16 : find_max_entail_wit_16.
Proof.
  pre_process_default.
  Exists row_ptr. Exists row_ptr2. Exists seen_l_2.
  split_pure_spatial.
  - sep_apply (char_ptr_array2_missing_i_split_two_158
      words_pre words_size_pre i row_ptr best_idx rows
      PreH9 PreH16 PreH1).
    entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_find_max_entail_wit_17_1_split_goal_1 : find_max_entail_wit_17_1_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_1_split_goal_2 : find_max_entail_wit_17_1_split_goal_2.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_1_split_goal_spatial : find_max_entail_wit_17_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_17_1 : find_max_entail_wit_17_1.
Proof.
  pre_process_default.
  Exists row_ptr. Exists row_ptr2. Exists seen_l_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_find_max_entail_wit_17_2_split_goal_1 : find_max_entail_wit_17_2_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_2_split_goal_2 : find_max_entail_wit_17_2_split_goal_2.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_2_split_goal_3 : find_max_entail_wit_17_2_split_goal_3.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_2_split_goal_spatial : find_max_entail_wit_17_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_17_2 : find_max_entail_wit_17_2.
Proof.
  pre_process_default.
  Exists row_ptr. Exists row_ptr2. Exists seen_l_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + assert (Hvalid_i : valid_string (row_payload_z_158 (Znth i rows nil))).
      { pose proof (PreH7) as Hwf. unfold rows_well_formed_158 in Hwf.
        destruct Hwf as [_ Hwf']. specialize (Hwf' i (conj PreH9 PreH10)). hnf in Hwf'.
        destruct Hwf' as [_ [Hvalid_i _]]. exact Hvalid_i. }
      assert (Hvalid_b : valid_string (row_payload_z_158 (Znth best_idx rows nil))).
      { pose proof (PreH7) as Hwf. unfold rows_well_formed_158 in Hwf.
        destruct Hwf as [_ Hwf']. specialize (Hwf' best_idx (conj PreH16 PreH17)). hnf in Hwf'.
        destruct Hwf' as [_ [Hvalid_b _]]. exact Hvalid_b. }
      unfold strcmp_negative_158. intros Hret_lt.
      apply strcmp_result_lt_string_le_158 with (ret := cmp);
        try assumption.
Qed.

Lemma proof_of_find_max_entail_wit_17_3 : find_max_entail_wit_17_3.
Proof.
  pre_process_default.
  Exists seen_l_2. Exists row_ptr. Exists row_ptr2.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + subst unique.
      apply best_prefix_state_158_step_update_tie; try assumption; try lia.
      * subst maxu.
        assert (Hsn : strcmp_negative_158 (row_payload_z_158 (Znth i rows nil))
                                     (row_payload_z_158 (Znth best_idx rows nil)) cmp) by assumption.
        unfold strcmp_negative_158 in Hsn. apply Hsn. lia.
Qed.

Lemma proof_of_find_max_entail_wit_17_4_split_goal_1 : find_max_entail_wit_17_4_split_goal_1.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_4_split_goal_2 : find_max_entail_wit_17_4_split_goal_2.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_4_split_goal_3 : find_max_entail_wit_17_4_split_goal_3.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_4_split_goal_4 : find_max_entail_wit_17_4_split_goal_4.
Proof. Abort.
Lemma proof_of_find_max_entail_wit_17_4_split_goal_spatial : find_max_entail_wit_17_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_17_4 : find_max_entail_wit_17_4.
Proof.
  pre_process_default.
  Exists seen_l_2. Exists row_ptr. Exists row_ptr2.
  split_pure_spatial.
  - unfold StorePtrAsElement.storeA. rewrite !sizeof_ptr.
    sep_apply (char_ptr_array2_missing_two_merge_full_158
      words_pre words_size_pre i row_ptr best_idx row_ptr2 rows
      PreH9 PreH16 PreH1).
    entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_find_max_entail_wit_18_split_goal_emp : find_max_entail_wit_18_split_goal_emp.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_18 : find_max_entail_wit_18.
Proof.
  pre_process_default.
  Exists seen_l_2. Exists row_ptr.
  split_pure_spatial.
  - unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
    pose proof (CharPtrArray2.missing_i_merge_to_full
      words_pre i words_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr in Hmerge.
    sep_apply Hmerge; try lia. rewrite replace_Znth_Znth by lia.
    cancel (CharPtrArray2.full words_pre words_size_pre rows).
    cancel (IntArray.full ( &( "seen" ) ) 128 seen_l_2).
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + apply best_prefix_state_158_step_keep; try assumption; try lia.
      * subst unique. lia.
      * intros Htie. subst unique. subst maxu. apply string_le_refl_158.
Qed.

Lemma proof_of_find_max_entail_wit_19 : find_max_entail_wit_19.
Proof.
  pre_process_default. Exists seen_l_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_find_max_entail_wit_20_split_goal_spatial : find_max_entail_wit_20_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_20 : find_max_entail_wit_20.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    words_pre best_idx_2 words_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr0.
    Exists row_ptr0.
    unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
      (Zlength (Znth best_idx_2 rows nil)) (Znth best_idx_2 rows nil))
        (Znth best_idx_2 rows nil)).
    entailer!.
    all: try (split_pures; all: dump_pre_spatial; try lia; try assumption).
Qed.

Lemma proof_of_find_max_return_wit_1 : find_max_return_wit_1.
Proof.
  left. pre_process_default.
  Exists row_ptr_2. Exists best_idx_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial; try lia; try assumption.
    + apply best_prefix_state_158_final_spec; try assumption; try lia.
Qed.
