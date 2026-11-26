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
From SimpleC.EE.CAV.verify_20260708_06012020963_p101_words_string Require Import p101_words_string_goal.
From SimpleC.EE.CAV.verify_20260708_06012020963_p101_words_string Require Import p101_words_string_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p101_words_string.
Local Open Scope sac.

Lemma proof_of_words_string_entail_wit_1_split_goal_1 : words_string_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply split_scan_state_101_initial.
Qed.

Lemma proof_of_words_string_entail_wit_1_split_goal_spatial : words_string_entail_wit_1_split_goal_spatial.
Proof.
  pre_process.
Qed.

Lemma proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - apply words_rows_heap_101_nil.
  - entailer!.
    apply split_scan_state_101_initial.
Qed.


Lemma proof_of_words_string_entail_wit_2 : words_string_entail_wit_2.
Proof.
  pre_process.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  - subst start.
    exact PreH17.
  - subst output_ptrs_2 out_size.
    rewrite Zlength_nil.
    lia.
  - subst output_rows_2 out_size.
    rewrite Zlength_nil.
    lia.
  - subst n.
    unfold string_length.
    pose proof (Zlength_nonneg str_l).
    lia.
Qed.


Lemma proof_of_words_string_entail_wit_3_1 : words_string_entail_wit_3_1.
Proof.
  pre_process.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_3_2 : words_string_entail_wit_3_2.
Proof.
  pre_process.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_3_3 : words_string_entail_wit_3_3.
Proof.
  pre_process.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_3_4 : words_string_entail_wit_3_4.
Proof.
  pre_process.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_4_1 : words_string_entail_wit_4_1.
Proof.
  pre_process.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg w 0 (len + 1)).
  - entailer!.
  - cancel (CharArray.undef_seg w 0 (len + 1)).
    replace (word_payload_101 str_l start (start + 0)) with (@nil Z).
    + rewrite CharArray.undef_seg_empty.
      rewrite CharArray.seg_empty.
      entailer!.
    + symmetry.
      replace (start + 0) with start by lia.
      apply word_payload_101_empty.
Qed.


Lemma proof_of_words_string_entail_wit_4_2 : words_string_entail_wit_4_2.
Proof.
  pre_process.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg w 0 (len + 1)).
  - entailer!.
  - cancel (CharArray.undef_seg w 0 (len + 1)).
    replace (word_payload_101 str_l start (start + 0)) with (@nil Z).
    + rewrite CharArray.undef_seg_empty.
      rewrite CharArray.seg_empty.
      entailer!.
    + symmetry.
      replace (start + 0) with start by lia.
      apply word_payload_101_empty.
Qed.


Lemma proof_of_words_string_entail_wit_5_1 : words_string_entail_wit_5_1.
Proof.
  pre_process.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  unfold store_string.
  entailer!.
  rewrite (word_payload_101_step_offset_c_string str_l start k).
  - change (naive_C_Rules.c_string str_l) with (c_string str_l).
    cancel (CharArray.seg w 0 (k + 1)
      (word_payload_101 str_l start (start + k) +::
       Znth (start + k) (c_string str_l) 0)).
  - exact PreH6.
  - exact PreH10.
  - unfold string_length in PreH3.
    lia.
Qed.


Lemma proof_of_words_string_entail_wit_5_2 : words_string_entail_wit_5_2.
Proof.
  pre_process.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  unfold store_string.
  entailer!.
  rewrite (word_payload_101_step_offset_c_string str_l start k).
  - change (naive_C_Rules.c_string str_l) with (c_string str_l).
    cancel (CharArray.seg w 0 (k + 1)
      (word_payload_101 str_l start (start + k) +::
       Znth (start + k) (c_string str_l) 0)).
  - exact PreH6.
  - exact PreH10.
  - unfold string_length in PreH3.
    lia.
Qed.


Lemma proof_of_words_string_entail_wit_6_1 : words_string_entail_wit_6_1.
Proof.
  pre_process.
  Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hklen : k = len) by lia.
  entailer!.
  subst k.
  replace (start + len) with i by lia.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_6_2 : words_string_entail_wit_6_2.
Proof.
  pre_process.
  Left.
  Exists output_ptrs_2 output_rows_2.
  assert (Hklen : k = len) by lia.
  entailer!.
  subst k.
  replace (start + len) with i by lia.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_7_1 : words_string_entail_wit_7_1.
Proof.
  pre_process.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  unfold store_string.
  entailer!.
  rewrite CharArray.undef_seg_empty.
  rewrite word_row_101_unfold.
  sep_apply_l_atomic (CharArray.seg_to_full w 0 (len + 1)
    (word_payload_101 str_l start i +:: 0)).
  replace (w + 0 * sizeof (CHAR)) with w by lia.
  replace (len + 1 - 0) with (len + 1) by lia.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_7_2 : words_string_entail_wit_7_2.
Proof.
  pre_process.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  unfold store_string.
  entailer!.
  rewrite CharArray.undef_seg_empty.
  rewrite word_row_101_unfold.
  sep_apply_l_atomic (CharArray.seg_to_full w 0 (len + 1)
    (word_payload_101 str_l start i +:: 0)).
  replace (w + 0 * sizeof (CHAR)) with w by lia.
  replace (len + 1 - 0) with (len + 1) by lia.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_8_1 : words_string_entail_wit_8_1.
Proof.
  pre_process.
  assert (Hrowlen : Zlength (word_row_101 str_l start i) = len + 1).
  { unfold word_row_101.
    rewrite c_string_Zlength.
    unfold naive_C_Rules.string_length.
    rewrite Zlength_word_payload_101.
    - lia.
    - lia.
    - unfold string_length in PreH3. lia.
  }
  assert (Hch : Znth i (c_string str_l) 0 = 44).
  { rewrite <- PreH15. exact PreH16. }
  Right.
  Exists (output_ptrs_2 ++ cons w nil) (output_rows_2 ++ cons (word_row_101 str_l start i) nil).
  entailer!.
  - unfold store_string.
    entailer!.
    rewrite <- Hrowlen.
    sep_apply_l_atomic (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w (word_row_101 str_l start i)).
    + entailer!.
    + entailer!.
  - apply (split_scan_state_101_step_delim_nonempty str_l i start output_rows_2).
    + exact PreH26.
    + lia.
    + apply is_delim_z_101_true_44.
      * unfold string_length in PreH3. lia.
      * exact Hch.
    + unfold string_length in PreH3. lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.


Lemma proof_of_words_string_entail_wit_8_2 : words_string_entail_wit_8_2.
Proof.
  pre_process.
  assert (Hrowlen : Zlength (word_row_101 str_l start i) = len + 1).
  { unfold word_row_101.
    rewrite c_string_Zlength.
    unfold naive_C_Rules.string_length.
    rewrite Zlength_word_payload_101.
    - lia.
    - lia.
    - unfold string_length in PreH3. lia.
  }
  assert (Hch : Znth i (c_string str_l) 0 = 32).
  { rewrite <- PreH15. exact PreH16. }
  Left.
  Exists (output_ptrs_2 ++ cons w nil) (output_rows_2 ++ cons (word_row_101 str_l start i) nil).
  entailer!.
  - unfold store_string.
    entailer!.
    rewrite <- Hrowlen.
    sep_apply_l_atomic (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w (word_row_101 str_l start i)).
    + entailer!.
    + entailer!.
  - apply (split_scan_state_101_step_delim_nonempty str_l i start output_rows_2).
    + exact PreH26.
    + lia.
    + apply is_delim_z_101_true_32.
      * unfold string_length in PreH3. lia.
      * exact Hch.
    + unfold string_length in PreH3. lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.


Lemma proof_of_words_string_entail_wit_9_1 : words_string_entail_wit_9_1.
Proof.
  pre_process.
  assert (Hch : Znth i (c_string str_l) 0 = 44) by exact PreH2.
  assert (Hstart : start = -1) by lia.
  subst start.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  apply (split_scan_state_101_step_delim_empty str_l i output_rows_2).
  - exact PreH26.
  - apply is_delim_z_101_true_44.
    + unfold string_length in PreH5. lia.
    + exact Hch.
  - unfold string_length in PreH5. lia.
Qed.


Lemma proof_of_words_string_entail_wit_9_2 : words_string_entail_wit_9_2.
Proof.
  pre_process.
  assert (Hch : Znth i (c_string str_l) 0 = 44) by exact PreH2.
  assert (Hstart : start = -1) by lia.
  subst start.
  Left. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  apply (split_scan_state_101_step_delim_empty str_l i output_rows_2).
  - exact PreH26.
  - apply is_delim_z_101_true_44.
    + unfold string_length in PreH5. lia.
    + exact Hch.
  - unfold string_length in PreH5. lia.
Qed.


Lemma proof_of_words_string_entail_wit_9_3 : words_string_entail_wit_9_3.
Proof.
  pre_process.
  assert (Hch : Znth i (c_string str_l) 0 = 32) by exact PreH2.
  assert (Hstart : start = -1) by lia.
  subst start.
  Left. Left. Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  apply (split_scan_state_101_step_delim_empty str_l i output_rows_2).
  - exact PreH25.
  - apply is_delim_z_101_true_32.
    + unfold string_length in PreH4. lia.
    + exact Hch.
  - unfold string_length in PreH4. lia.
Qed.


Lemma proof_of_words_string_entail_wit_9_4 : words_string_entail_wit_9_4.
Proof.
  pre_process.
  assert (Hch : Znth i (c_string str_l) 0 = 32) by exact PreH2.
  assert (Hstart : start = -1) by lia.
  subst start.
  Left. Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  apply (split_scan_state_101_step_delim_empty str_l i output_rows_2).
  - exact PreH25.
  - apply is_delim_z_101_true_32.
    + unfold string_length in PreH4. lia.
    + exact Hch.
  - unfold string_length in PreH4. lia.
Qed.


Lemma proof_of_words_string_entail_wit_10_1 : words_string_entail_wit_10_1.
Proof.
  pre_process.
  assert (Hi : 0 <= i < Zlength str_l) by (unfold string_length in PreH5; lia).
  assert (Hchar_bounds : 0 <= Znth i (c_string str_l) 0 /\ Znth i (c_string str_l) 0 <= 127).
  { rewrite c_string_Znth_before_101 by exact Hi.
    pose proof (PreH23 i Hi) as Hv.
    unfold valid_words_char_101 in Hv.
    destruct Hv as [Hv | [Hv | [Hv | Hv]]]; lia.
  }
  destruct Hchar_bounds as [Hchar_lo Hchar_hi].
  assert (Hnondelim : is_delim_z_101 (Znth i str_l 0) = false).
  { apply is_delim_z_101_false_from_neq; [exact Hi | exact PreH3 | exact PreH2]. }
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  apply (split_scan_state_101_step_nondelim_continue str_l i start output_rows_2).
  - exact PreH26.
  - lia.
  - exact Hnondelim.
  - lia.
Qed.


Lemma proof_of_words_string_entail_wit_10_2 : words_string_entail_wit_10_2.
Proof.
  pre_process.
  assert (Hi : 0 <= i < Zlength str_l) by (unfold string_length in PreH5; lia).
  assert (Hchar_bounds : 0 <= Znth i (c_string str_l) 0 /\ Znth i (c_string str_l) 0 <= 127).
  { rewrite c_string_Znth_before_101 by exact Hi.
    pose proof (PreH23 i Hi) as Hv.
    unfold valid_words_char_101 in Hv.
    destruct Hv as [Hv | [Hv | [Hv | Hv]]]; lia.
  }
  destruct Hchar_bounds as [Hchar_lo Hchar_hi].
  assert (Hnondelim : is_delim_z_101 (Znth i str_l 0) = false).
  { apply is_delim_z_101_false_from_neq; [exact Hi | exact PreH3 | exact PreH2]. }
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  apply (split_scan_state_101_step_nondelim_continue str_l i start output_rows_2).
  - exact PreH26.
  - lia.
  - exact Hnondelim.
  - lia.
Qed.


Lemma proof_of_words_string_entail_wit_10_3 : words_string_entail_wit_10_3.
Proof.
  pre_process.
  assert (Hi : 0 <= i < Zlength str_l) by (unfold string_length in PreH5; lia).
  assert (Hchar_bounds : 0 <= Znth i (c_string str_l) 0 /\ Znth i (c_string str_l) 0 <= 127).
  { rewrite c_string_Znth_before_101 by exact Hi.
    pose proof (PreH23 i Hi) as Hv.
    unfold valid_words_char_101 in Hv.
    destruct Hv as [Hv | [Hv | [Hv | Hv]]]; lia.
  }
  destruct Hchar_bounds as [Hchar_lo Hchar_hi].
  assert (Hnondelim : is_delim_z_101 (Znth i str_l 0) = false).
  { apply is_delim_z_101_false_from_neq; [exact Hi | exact PreH3 | exact PreH2]. }
  assert (Hstart : start = -1) by lia.
  subst start.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  apply (split_scan_state_101_step_nondelim_start str_l i output_rows_2).
  - exact PreH26.
  - exact Hnondelim.
  - lia.
Qed.


Lemma proof_of_words_string_entail_wit_10_4 : words_string_entail_wit_10_4.
Proof.
  pre_process.
  assert (Hi : 0 <= i < Zlength str_l) by (unfold string_length in PreH5; lia).
  assert (Hchar_bounds : 0 <= Znth i (c_string str_l) 0 /\ Znth i (c_string str_l) 0 <= 127).
  { rewrite c_string_Znth_before_101 by exact Hi.
    pose proof (PreH23 i Hi) as Hv.
    unfold valid_words_char_101 in Hv.
    destruct Hv as [Hv | [Hv | [Hv | Hv]]]; lia.
  }
  destruct Hchar_bounds as [Hchar_lo Hchar_hi].
  assert (Hnondelim : is_delim_z_101 (Znth i str_l 0) = false).
  { apply is_delim_z_101_false_from_neq; [exact Hi | exact PreH3 | exact PreH2]. }
  assert (Hstart : start = -1) by lia.
  subst start.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  apply (split_scan_state_101_step_nondelim_start str_l i output_rows_2).
  - exact PreH26.
  - exact Hnondelim.
  - lia.
Qed.


Lemma proof_of_words_string_entail_wit_11_1 : words_string_entail_wit_11_1.
Proof.
  pre_process.
  assert (Hrows_bound : Zlength output_rows_2 <= i + 1).
  { pose proof PreH20 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [Hrows _]].
    subst output_rows_2.
    unfold split_completed_rows_101, split_completed_payloads_101.
    destruct (split_state_nat_101 (Z.to_nat (i + 1)) str_l) as [payloads cur] eqn:Hst.
    simpl.
    rewrite Zlength_map_101.
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
  }
  assert (Hout_nonneg : 0 <= out_size) by (rewrite PreH18; apply Zlength_nonneg).
  assert (Hstart_bounds : -1 <= start /\ start < i + 1).
  { pose proof PreH20 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [_ [[_ Hstart] | [Hstart _]]]]; lia.
  }
  destruct Hstart_bounds as [Hstart_lo Hstart_hi].
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!; try exact Hout_nonneg.
Qed.


Lemma proof_of_words_string_entail_wit_11_2 : words_string_entail_wit_11_2.
Proof.
  pre_process.
  assert (Hrows_bound : Zlength output_rows_2 <= i + 1).
  { pose proof PreH20 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [Hrows _]].
    subst output_rows_2.
    unfold split_completed_rows_101, split_completed_payloads_101.
    destruct (split_state_nat_101 (Z.to_nat (i + 1)) str_l) as [payloads cur] eqn:Hst.
    simpl.
    rewrite Zlength_map_101.
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
  }
  assert (Hout_nonneg : 0 <= out_size) by (rewrite PreH18; apply Zlength_nonneg).
  assert (Hstart_bounds : -1 <= start /\ start < i + 1).
  { pose proof PreH20 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [_ [[_ Hstart] | [Hstart _]]]]; lia.
  }
  destruct Hstart_bounds as [Hstart_lo Hstart_hi].
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!; try exact Hout_nonneg.
Qed.


Lemma proof_of_words_string_entail_wit_11_3 : words_string_entail_wit_11_3.
Proof.
  pre_process.
  assert (Hrows_bound : Zlength output_rows_2 <= i + 1).
  { pose proof PreH21 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [Hrows _]].
    subst output_rows_2.
    unfold split_completed_rows_101, split_completed_payloads_101.
    destruct (split_state_nat_101 (Z.to_nat (i + 1)) str_l) as [payloads cur] eqn:Hst.
    simpl.
    rewrite Zlength_map_101.
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
  }
  assert (Hout_nonneg : 0 <= out_size) by (rewrite PreH19; apply Zlength_nonneg).
  subst start.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!; try exact Hout_nonneg.
Qed.


Lemma proof_of_words_string_entail_wit_11_4 : words_string_entail_wit_11_4.
Proof.
  pre_process.
  assert (Hrows_bound : Zlength output_rows_2 <= i + 1).
  { pose proof PreH21 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [Hrows _]].
    subst output_rows_2.
    unfold split_completed_rows_101, split_completed_payloads_101.
    destruct (split_state_nat_101 (Z.to_nat (i + 1)) str_l) as [payloads cur] eqn:Hst.
    simpl.
    rewrite Zlength_map_101.
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
  }
  assert (Hout_nonneg : 0 <= out_size) by (rewrite PreH19; apply Zlength_nonneg).
  subst start.
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!; try exact Hout_nonneg.
Qed.


Lemma proof_of_words_string_entail_wit_11_5 : words_string_entail_wit_11_5.
Proof.
  pre_process.
  assert (Hrows_bound : Zlength output_rows_2 <= i + 1).
  { pose proof PreH21 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [Hrows _]].
    subst output_rows_2.
    unfold split_completed_rows_101, split_completed_payloads_101.
    destruct (split_state_nat_101 (Z.to_nat (i + 1)) str_l) as [payloads cur] eqn:Hst.
    simpl.
    rewrite Zlength_map_101.
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
  }
  assert (Hout_nonneg : 0 <= out_size) by (rewrite PreH19; apply Zlength_nonneg).
  subst start.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!; try exact Hout_nonneg.
Qed.


Lemma proof_of_words_string_entail_wit_11_6 : words_string_entail_wit_11_6.
Proof.
  pre_process.
  assert (Hrows_bound : Zlength output_rows_2 <= i + 1).
  { pose proof PreH21 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [Hrows _]].
    subst output_rows_2.
    unfold split_completed_rows_101, split_completed_payloads_101.
    destruct (split_state_nat_101 (Z.to_nat (i + 1)) str_l) as [payloads cur] eqn:Hst.
    simpl.
    rewrite Zlength_map_101.
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
  }
  assert (Hout_nonneg : 0 <= out_size) by (rewrite PreH19; apply Zlength_nonneg).
  subst start.
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!; try exact Hout_nonneg.
Qed.


Lemma proof_of_words_string_entail_wit_11_7 : words_string_entail_wit_11_7.
Proof.
  pre_process.
  assert (Hrows_bound : Zlength output_rows_2 <= i + 1).
  { pose proof PreH23 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [Hrows _]].
    subst output_rows_2.
    unfold split_completed_rows_101, split_completed_payloads_101.
    destruct (split_state_nat_101 (Z.to_nat (i + 1)) str_l) as [payloads cur] eqn:Hst.
    simpl.
    rewrite Zlength_map_101.
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
  }
  assert (Hout_nonneg : 0 <= out_size) by (rewrite PreH21; apply Zlength_nonneg).
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!; try exact Hout_nonneg.
Qed.


Lemma proof_of_words_string_entail_wit_11_8 : words_string_entail_wit_11_8.
Proof.
  pre_process.
  assert (Hrows_bound : Zlength output_rows_2 <= i + 1).
  { pose proof PreH23 as Hstate.
    unfold split_scan_state_101 in Hstate.
    destruct Hstate as [_ [Hrows _]].
    subst output_rows_2.
    unfold split_completed_rows_101, split_completed_payloads_101.
    destruct (split_state_nat_101 (Z.to_nat (i + 1)) str_l) as [payloads cur] eqn:Hst.
    simpl.
    rewrite Zlength_map_101.
    pose proof (split_state_nat_101_rows_bound _ _ _ _ Hst) as Hbound.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
  }
  assert (Hout_nonneg : 0 <= out_size) by (rewrite PreH21; apply Zlength_nonneg).
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!; try exact Hout_nonneg.
Qed.


Lemma proof_of_words_string_entail_wit_12_1 : words_string_entail_wit_12_1.
Proof.
  right.
  pre_process.
  assert (Hi_n : i = n) by lia.
  subst i.
  Exists output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_12_2 : words_string_entail_wit_12_2.
Proof.
  right.
  pre_process.
  assert (Hi_n : i = n) by lia.
  subst i.
  Exists output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_13 : words_string_entail_wit_13.
Proof.
  right.
  pre_process.
  Exists output_rows_2.
  entailer!.
  replace (start + 0) with start by lia.
  apply word_payload_101_empty.
Qed.


Lemma proof_of_words_string_entail_wit_14 : words_string_entail_wit_14.
Proof.
  right.
  pre_process.
  Exists output_rows_2.
  entailer!.
  symmetry.
  apply word_payload_101_step_offset_c_string.
  - exact PreH6.
  - exact PreH9.
  - unfold string_length in PreH3.
    lia.
Qed.


Lemma proof_of_words_string_entail_wit_15 : words_string_entail_wit_15.
Proof.
  right.
  pre_process.
  assert (Hklen : k = len) by lia.
  subst k.
  replace (start + len) with n by lia.
  Exists output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_16 : words_string_entail_wit_16.
Proof.
  right.
  pre_process.
  Exists output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_17_1 : words_string_entail_wit_17_1.
Proof.
  pre_process.
  assert (Hi_n : i = n) by lia.
  subst i.
  assert (Hstart : start = -1) by lia.
  subst start.
  assert (Hrows_words : output_rows_2 = words_output_rows_101 str_l).
  {
    rewrite PreH3 in PreH24.
    apply split_scan_state_101_final_empty.
    exact PreH24.
  }
  assert (Hspec : problem_101_spec_z str_l output_rows_2).
  {
    rewrite Hrows_words.
    apply problem_101_spec_z_words_output_rows_101.
    exact PreH20.
  }
  Right.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_17_2 : words_string_entail_wit_17_2.
Proof.
  pre_process.
  assert (Hi_n : i = n) by lia.
  subst i.
  assert (Hstart : start = -1) by lia.
  subst start.
  assert (Hrows_words : output_rows_2 = words_output_rows_101 str_l).
  {
    rewrite PreH3 in PreH24.
    apply split_scan_state_101_final_empty.
    exact PreH24.
  }
  assert (Hspec : problem_101_spec_z str_l output_rows_2).
  {
    rewrite Hrows_words.
    apply problem_101_spec_z_words_output_rows_101.
    exact PreH20.
  }
  Left.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
Qed.


Lemma proof_of_words_string_entail_wit_17_3 : words_string_entail_wit_17_3.
Proof.
  pre_process.
  assert (Hrowlen : Zlength (word_row_101 str_l start n) = len + 1).
  {
    rewrite word_row_101_unfold.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Zlength_word_payload_101.
    - lia.
    - lia.
    - rewrite PreH3.
      unfold string_length.
      lia.
  }
  assert (Hrows_words :
    output_rows_2 ++ cons (word_row_101 str_l start n) nil =
      words_output_rows_101 str_l).
  {
    replace n with (Zlength str_l) by (rewrite PreH3; unfold string_length; reflexivity).
    rewrite PreH3 in PreH23.
    unfold string_length in PreH23.
    apply split_scan_state_101_final_nonempty.
    - exact PreH23.
    - rewrite PreH3 in PreH7.
      unfold string_length in PreH7.
      lia.
  }
  assert (Hspec :
    problem_101_spec_z str_l
      (output_rows_2 ++ cons (word_row_101 str_l start n) nil)).
  {
    rewrite Hrows_words.
    apply problem_101_spec_z_words_output_rows_101.
    exact PreH19.
  }
  Right.
  Exists (output_ptrs_2 ++ cons w nil)
    (output_rows_2 ++ cons (word_row_101 str_l start n) nil).
  entailer!.
  - unfold store_string.
    entailer!.
    rewrite <- Hrowlen.
    sep_apply_l_atomic (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w
      (word_row_101 str_l start n)).
    + entailer!.
    + entailer!.
  - rewrite !Zlength_app_cons.
    lia.
  - rewrite !Zlength_app_cons.
    lia.
Qed.


Lemma proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Proof.
  right.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  rewrite <- PreH18.
  rewrite <- PreH2.
  entailer!.
Qed.


Lemma proof_of_words_string_return_wit_2 : words_string_return_wit_2.
Proof.
  right.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  rewrite <- PreH18.
  rewrite <- PreH2.
  entailer!.
Qed.
