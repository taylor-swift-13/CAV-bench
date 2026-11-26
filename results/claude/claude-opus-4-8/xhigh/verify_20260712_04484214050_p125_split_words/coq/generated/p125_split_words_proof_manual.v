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
From SimpleC.EE.CAV.verify_20260712_04484214050_p125_split_words Require Import p125_split_words_goal.
From SimpleC.EE.CAV.verify_20260712_04484214050_p125_split_words Require Import p125_split_words_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p125_split_words.
Local Open Scope sac.

Lemma proof_of_write_decimal_safety_wit_4_split_goal_1 : write_decimal_safety_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_write_decimal_safety_wit_4_split_goal_2 : write_decimal_safety_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_write_decimal_safety_wit_4 : write_decimal_safety_wit_4.
Proof.
  pre_process. entailer!;
  pose proof (Z.rem_bound_pos tmp 10 PreH4 ltac:(lia)); lia.
Qed.

Lemma proof_of_write_decimal_entail_wit_1_split_goal_1 : write_decimal_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_write_decimal_entail_wit_1_split_goal_spatial : write_decimal_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_write_decimal_entail_wit_1 : write_decimal_entail_wit_1.
Proof.
  aggressive_pre_process.
  replace (digits_pre - 1 + 1) with digits_pre by lia.
  sep_apply (CharArray.undef_full_split_to_undef_seg buf_pre digits_pre (digits_pre + 1) ltac:(lia)).
  sep_apply (CharArray.undef_seg_to_undef_full buf_pre 0 digits_pre).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  entailer!.
  unfold decimal_write_state_125. rewrite Zlength_nil. split; lia.
Qed.

Lemma proof_of_write_decimal_entail_wit_2 : write_decimal_entail_wit_2.
Proof.
  aggressive_pre_process.
  Exists (signed_last_nbits (48 + tmp % 10) 8 :: done_2).
  replace (pos - 1 + 1) with pos by lia.
  replace (digits_pre - (pos - 1) - 1) with (digits_pre - pos) by lia.
  pose proof (CharArray.undef_missing_i_to_undef_seg_tail buf_pre 0 (pos + 1) ltac:(lia)) as Hundef.
  replace (pos + 1 - 1) with pos in Hundef by lia.
  sep_apply Hundef.
  sep_apply (CharArray.undef_seg_to_undef_full buf_pre 0 pos).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  sep_apply (CharArray.seg_single buf_pre pos (signed_last_nbits (48 + tmp % 10) 8)).
  sep_apply (CharArray.full_to_seg (buf_pre + (pos + 1) * sizeof(CHAR)) (digits_pre - pos - 1) done_2).
  replace (digits_pre - pos - 1) with (digits_pre - (pos + 1)) by lia.
  rewrite <- (CharArray.seg_0_shift buf_pre (pos + 1) digits_pre done_2).
  sep_apply (CharArray.seg_merge_to_seg buf_pre pos (pos + 1) digits_pre (signed_last_nbits (48 + tmp % 10) 8 :: nil) done_2).
  sep_apply (CharArray.seg_to_full buf_pre pos digits_pre (signed_last_nbits (48 + tmp % 10) 8 :: done_2)).
  2:{ lia. }
  entailer!.
  - unfold decimal_write_state_125 in *. rewrite Zlength_cons. lia.
  - rewrite zdiv_equiv by lia.
    pose proof (Z.div_le_upper_bound tmp 10 tmp ltac:(lia) ltac:(lia)). lia.
  - rewrite zdiv_equiv by lia. apply Z.div_pos; lia.
Qed.

Lemma proof_of_write_decimal_return_wit_1 : write_decimal_return_wit_1.
Proof.
  aggressive_pre_process.
  assert (pos = -1) by lia. subst pos.
  Exists done.
  replace (-1 + 1) with 0 by lia.
  replace (digits_pre - -1 - 1) with digits_pre by lia.
  rewrite Z.mul_0_l, Z.add_0_r.
  unfold c_string.
  unfold decimal_write_state_125 in PreH9.
  entailer!.
  sep_apply (CharArray.seg_single buf_pre digits_pre 0).
  sep_apply (CharArray.full_to_seg buf_pre digits_pre done).
  sep_apply (CharArray.seg_merge_to_seg buf_pre 0 digits_pre (digits_pre + 1) done (0 :: nil)); [ | lia].
  sep_apply (CharArray.seg_to_full buf_pre 0 (digits_pre + 1) (done ++ 0 :: nil)).
  rewrite Z.mul_0_l, Z.add_0_r.
  replace (digits_pre + 1 - 0) with (digits_pre + 1) by lia.
  entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_1_1 : split_words_entail_wit_1_1.
Proof.
  pre_process. Right.
  unfold store_string. entailer!.
  - apply (strchr_result_nonzero_contains_zb_125 str_l 44 retval_5 txt_pre); [lia | exact PreH2 | exact PreH6].
  - rewrite PreH1 in PreH7. apply (strchr_result_zero_contains_zb_125 str_l 32 txt_pre); [lia | exact PreH7].
Qed.

Lemma proof_of_split_words_entail_wit_1_2 : split_words_entail_wit_1_2.
Proof.
  pre_process. Left.
  unfold store_string. entailer!.
  apply (strchr_result_nonzero_contains_zb_125 str_l 32 retval_2 txt_pre); [lia | exact PreH2 | exact PreH6].
Qed.

Lemma proof_of_split_words_entail_wit_2_1 : split_words_entail_wit_2_1.
Proof.
  pre_process. Left. Right.
  Exists (@nil Z) (@nil (list Z)). entailer!.
  1:{ sep_apply (PtrArray.undef_full_to_undef_seg data (n + 1)).
      rewrite PreH5. simpl. rewrite (PtrArray.seg_empty data 0 0). entailer!. }
  - unfold split_scan_state_125. split; [| split].
    + split; [lia | apply string_length_nonneg].
    + unfold split_completed_rows_125, split_completed_payloads_125; simpl; reflexivity.
    + left. unfold split_scan_current_125; simpl; split; [reflexivity | exact PreH6].
  - rewrite PreH1; apply string_length_nonneg.
Qed.

Lemma proof_of_split_words_entail_wit_2_2 : split_words_entail_wit_2_2.
Proof.
  pre_process. Left. Left. Right.
  Exists (@nil Z) (@nil (list Z)). entailer!.
  1:{ sep_apply (PtrArray.undef_full_to_undef_seg data (n + 1)).
      rewrite PreH5. simpl. rewrite (PtrArray.seg_empty data 0 0). entailer!. }
  - unfold split_scan_state_125. split; [| split].
    + split; [lia | apply string_length_nonneg].
    + unfold split_completed_rows_125, split_completed_payloads_125; simpl; reflexivity.
    + left. unfold split_scan_current_125; simpl; split; [reflexivity | exact PreH6].
  - rewrite PreH1; apply string_length_nonneg.
Qed.

Lemma proof_of_split_words_entail_wit_3_1 : split_words_entail_wit_3_1.
Proof.
  pre_process. Left. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  replace (start + 0) with start by lia.
  rewrite word_payload_125_empty.
  unfold store_string. entailer!.
  1:{ sep_apply (CharArray.undef_full_to_undef_seg retval (i - start + 1)).
      rewrite (CharArray.full_empty retval 0). entailer!. }
  all: first
    [ (unfold split_scan_state_125 in PreH30;
       destruct PreH30 as [_ [_ [[_ Hs] | [_ Hcur]]]]; [lia | exact Hcur])
    | (apply Zlength_word_payload_125; [lia | change (Zlength str_l) with (string_length str_l); lia]) ].
Qed.

Lemma proof_of_split_words_entail_wit_3_2 : split_words_entail_wit_3_2.
Proof.
  pre_process. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  replace (start + 0) with start by lia.
  rewrite word_payload_125_empty.
  unfold store_string. entailer!.
  1:{ sep_apply (CharArray.undef_full_to_undef_seg retval (i - start + 1)).
      rewrite (CharArray.full_empty retval 0). entailer!. }
  all: first
    [ (unfold split_scan_state_125 in PreH29;
       destruct PreH29 as [_ [_ [[_ Hs] | [_ Hcur]]]]; [lia | exact Hcur])
    | (apply Zlength_word_payload_125; [lia | change (Zlength str_l) with (string_length str_l); lia]) ].
Qed.

Lemma proof_of_split_words_entail_wit_4_1 : split_words_entail_wit_4_1.
Proof.
  pre_process. Left. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hstep: word_payload_125 str_l start (start + k) +:: Znth (start + k) (c_string str_l) 0
                 = word_payload_125 str_l start (start + (k + 1))).
  { symmetry. apply word_payload_125_step_offset_c_string;
      [lia | lia | change (Zlength str_l) with (string_length str_l); lia]. }
  rewrite Hstep. unfold store_string. entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_4_2 : split_words_entail_wit_4_2.
Proof.
  pre_process. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hstep: word_payload_125 str_l start (start + k) +:: Znth (start + k) (c_string str_l) 0
                 = word_payload_125 str_l start (start + (k + 1))).
  { symmetry. apply word_payload_125_step_offset_c_string;
      [lia | lia | change (Zlength str_l) with (string_length str_l); lia]. }
  rewrite Hstep. unfold store_string. entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_5_1 : split_words_entail_wit_5_1.
Proof.
  pre_process. Left. Right.
  Exists (output_ptrs_2 ++ (w :: nil)) (output_rows_2 ++ (word_row_125 str_l start i :: nil)).
  assert (Hk : k = len) by lia. subst k.
  replace (start + len) with i by lia.
  rewrite <- word_row_125_unfold.
  replace (len + 1) with (Zlength (word_row_125 str_l start i)).
  2:{ rewrite word_row_125_unfold, Zlength_app, Zlength_cons, Zlength_nil.
      rewrite (Zlength_word_payload_125 str_l start i ltac:(lia)
                 ltac:(change (Zlength str_l) with (string_length str_l); lia)); lia. }
  sep_apply (split_words_rows_heap_125_app_single output_ptrs_2 output_rows_2 w (word_row_125 str_l start i)).
  2:{ lia. }
  unfold store_string. entailer!.
  assert (Hznth : Znth i str_l 0 = sep).
  { assert (Hc : Znth i (c_string str_l) 0 = sep) by congruence.
    rewrite <- Hc. symmetry. apply c_string_Znth_before_125.
    change (Zlength str_l) with (string_length str_l); lia. }
  all: first
    [ (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)
    | (apply split_scan_state_125_step_delim_nonempty;
       [ assumption | lia | exact Hznth
       | change (Zlength str_l) with (string_length str_l); lia ]) ].
Qed.

Lemma proof_of_split_words_entail_wit_5_2 : split_words_entail_wit_5_2.
Proof.
  pre_process. Left. Left. Right.
  Exists (output_ptrs_2 ++ (w :: nil)) (output_rows_2 ++ (word_row_125 str_l start i :: nil)).
  assert (Hk : k = len) by lia. subst k.
  replace (start + len) with i by lia.
  rewrite <- word_row_125_unfold.
  replace (len + 1) with (Zlength (word_row_125 str_l start i)).
  2:{ rewrite word_row_125_unfold, Zlength_app, Zlength_cons, Zlength_nil.
      rewrite (Zlength_word_payload_125 str_l start i ltac:(lia)
                 ltac:(change (Zlength str_l) with (string_length str_l); lia)); lia. }
  sep_apply (split_words_rows_heap_125_app_single output_ptrs_2 output_rows_2 w (word_row_125 str_l start i)).
  2:{ lia. }
  unfold store_string. entailer!.
  assert (Hznth : Znth i str_l 0 = sep).
  { assert (Hc : Znth i (c_string str_l) 0 = sep) by congruence.
    rewrite <- Hc. symmetry. apply c_string_Znth_before_125.
    change (Zlength str_l) with (string_length str_l); lia. }
  all: first
    [ (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)
    | (apply split_scan_state_125_step_delim_nonempty;
       [ assumption | lia | exact Hznth
       | change (Zlength str_l) with (string_length str_l); lia ]) ].
Qed.

Lemma proof_of_split_words_entail_wit_6_1 : split_words_entail_wit_6_1.
Proof.
  pre_process. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hstart: start = -1) by lia. subst start.
  entailer!.
  assert (Hznth : Znth i str_l 0 = sep).
  { assert (Hc : Znth i (c_string str_l) 0 = sep) by assumption.
    rewrite <- Hc. symmetry. apply c_string_Znth_before_125.
    change (Zlength str_l) with (string_length str_l); lia. }
  apply split_scan_state_125_step_delim_empty;
    [ assumption | exact Hznth | change (Zlength str_l) with (string_length str_l); lia ].
Qed.

Lemma proof_of_split_words_entail_wit_6_2 : split_words_entail_wit_6_2.
Proof.
  pre_process. Left. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hstart: start = -1) by lia. subst start.
  entailer!.
  assert (Hznth : Znth i str_l 0 = sep).
  { assert (Hc : Znth i (c_string str_l) 0 = sep) by assumption.
    rewrite <- Hc. symmetry. apply c_string_Znth_before_125.
    change (Zlength str_l) with (string_length str_l); lia. }
  apply split_scan_state_125_step_delim_empty;
    [ assumption | exact Hznth | change (Zlength str_l) with (string_length str_l); lia ].
Qed.

Lemma proof_of_split_words_entail_wit_7_1 : split_words_entail_wit_7_1.
Proof.
  pre_process. Left. Right.
  Exists output_ptrs_2 output_rows_2. entailer!.
  1:{ apply split_scan_state_125_step_nondelim_continue;
      [ assumption | lia
      | (enough (Znth i (c_string str_l) 0 = Znth i str_l 0) as Hc by (rewrite <- Hc; assumption);
         apply c_string_Znth_before_125; change (Zlength str_l) with (string_length str_l); lia)
      | change (Zlength str_l) with (string_length str_l); lia ]. }
  all: enough (0 <= Znth i (c_string str_l) 0 <= 127) by lia;
       apply all_ascii_c_string_Znth_125;
       [ assumption | change (Zlength str_l) with (string_length str_l); lia ].
Qed.

Lemma proof_of_split_words_entail_wit_7_2 : split_words_entail_wit_7_2.
Proof.
  pre_process. Left. Left. Right.
  Exists output_ptrs_2 output_rows_2. entailer!.
  1:{ apply split_scan_state_125_step_nondelim_continue;
      [ assumption | lia
      | (enough (Znth i (c_string str_l) 0 = Znth i str_l 0) as Hc by (rewrite <- Hc; assumption);
         apply c_string_Znth_before_125; change (Zlength str_l) with (string_length str_l); lia)
      | change (Zlength str_l) with (string_length str_l); lia ]. }
  all: enough (0 <= Znth i (c_string str_l) 0 <= 127) by lia;
       apply all_ascii_c_string_Znth_125;
       [ assumption | change (Zlength str_l) with (string_length str_l); lia ].
Qed.

Lemma proof_of_split_words_entail_wit_7_3 : split_words_entail_wit_7_3.
Proof.
  pre_process. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hstart: start = -1) by lia. subst start. entailer!.
  1:{ apply split_scan_state_125_step_nondelim_start;
      [ assumption
      | (enough (Znth i (c_string str_l) 0 = Znth i str_l 0) as Hc by (rewrite <- Hc; assumption);
         apply c_string_Znth_before_125; change (Zlength str_l) with (string_length str_l); lia)
      | change (Zlength str_l) with (string_length str_l); lia ]. }
  all: enough (0 <= Znth i (c_string str_l) 0 <= 127) by lia;
       apply all_ascii_c_string_Znth_125;
       [ assumption | change (Zlength str_l) with (string_length str_l); lia ].
Qed.

Lemma proof_of_split_words_entail_wit_7_4 : split_words_entail_wit_7_4.
Proof.
  pre_process. Left. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hstart: start = -1) by lia. subst start. entailer!.
  1:{ apply split_scan_state_125_step_nondelim_start;
      [ assumption
      | (enough (Znth i (c_string str_l) 0 = Znth i str_l 0) as Hc by (rewrite <- Hc; assumption);
         apply c_string_Znth_before_125; change (Zlength str_l) with (string_length str_l); lia)
      | change (Zlength str_l) with (string_length str_l); lia ]. }
  all: enough (0 <= Znth i (c_string str_l) 0 <= 127) by lia;
       apply all_ascii_c_string_Znth_125;
       [ assumption | change (Zlength str_l) with (string_length str_l); lia ].
Qed.

Lemma proof_of_split_words_entail_wit_9_1 : split_words_entail_wit_9_1.
Proof.
  pre_process. Left. Left. Right.
  assert (Hin: i = n) by lia. subst i.
  Exists output_ptrs_2 output_rows_2.
  replace (start + 0) with start by lia.
  rewrite word_payload_125_empty.
  unfold store_string. entailer!.
  1:{ sep_apply (CharArray.undef_full_to_undef_seg retval (n - start + 1)).
      rewrite (CharArray.full_empty retval 0). entailer!. }
  all: first
    [ (match goal with [ H : split_scan_state_125 _ _ _ _ _ |- _ ] =>
         unfold split_scan_state_125 in H;
         destruct H as [_ [_ [[_ Hs] | [_ Hcur]]]] end; [lia | exact Hcur])
    | (apply Zlength_word_payload_125; [lia | change (Zlength str_l) with (string_length str_l); lia]) ].
Qed.

Lemma proof_of_split_words_entail_wit_9_2 : split_words_entail_wit_9_2.
Proof.
  pre_process. Left. Right.
  assert (Hin: i = n) by lia. subst i.
  Exists output_ptrs_2 output_rows_2.
  replace (start + 0) with start by lia.
  rewrite word_payload_125_empty.
  unfold store_string. entailer!.
  1:{ sep_apply (CharArray.undef_full_to_undef_seg retval (n - start + 1)).
      rewrite (CharArray.full_empty retval 0). entailer!. }
  all: first
    [ (match goal with [ H : split_scan_state_125 _ _ _ _ _ |- _ ] =>
         unfold split_scan_state_125 in H;
         destruct H as [_ [_ [[_ Hs] | [_ Hcur]]]] end; [lia | exact Hcur])
    | (apply Zlength_word_payload_125; [lia | change (Zlength str_l) with (string_length str_l); lia]) ].
Qed.

Lemma proof_of_split_words_entail_wit_10_1 : split_words_entail_wit_10_1.
Proof.
  pre_process. Left. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hstep: word_payload_125 str_l start (start + k) +:: Znth (start + k) (c_string str_l) 0
                 = word_payload_125 str_l start (start + (k + 1))).
  { symmetry. apply word_payload_125_step_offset_c_string;
      [lia | lia | change (Zlength str_l) with (string_length str_l); lia]. }
  rewrite Hstep. unfold store_string. entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_10_2 : split_words_entail_wit_10_2.
Proof.
  pre_process. Left. Right.
  Exists output_ptrs_2 output_rows_2.
  assert (Hstep: word_payload_125 str_l start (start + k) +:: Znth (start + k) (c_string str_l) 0
                 = word_payload_125 str_l start (start + (k + 1))).
  { symmetry. apply word_payload_125_step_offset_c_string;
      [lia | lia | change (Zlength str_l) with (string_length str_l); lia]. }
  rewrite Hstep. unfold store_string. entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_11_1 : split_words_entail_wit_11_1.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_11_2 : split_words_entail_wit_11_2.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_11_3 : split_words_entail_wit_11_3.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_11_4 : split_words_entail_wit_11_4.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_12_split_goal_1 : split_words_entail_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_12_split_goal_2 : split_words_entail_wit_12_split_goal_2.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_12_split_goal_3 : split_words_entail_wit_12_split_goal_3.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_12_split_goal_4 : split_words_entail_wit_12_split_goal_4.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_12_split_goal_spatial : split_words_entail_wit_12_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_12 : split_words_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_13_1_split_goal_1 : split_words_entail_wit_13_1_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_1_split_goal_spatial : split_words_entail_wit_13_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_1 : split_words_entail_wit_13_1.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_13_2_split_goal_1 : split_words_entail_wit_13_2_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_2_split_goal_spatial : split_words_entail_wit_13_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_2 : split_words_entail_wit_13_2.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_13_3_split_goal_1 : split_words_entail_wit_13_3_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_3_split_goal_spatial : split_words_entail_wit_13_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_3 : split_words_entail_wit_13_3.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_13_4_split_goal_1 : split_words_entail_wit_13_4_split_goal_1.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_4_split_goal_spatial : split_words_entail_wit_13_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_split_words_entail_wit_13_4 : split_words_entail_wit_13_4.
Proof. Admitted. 

Lemma proof_of_split_words_entail_wit_14 : split_words_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_split_words_return_wit_1 : split_words_return_wit_1.
Proof. Admitted. 

Lemma proof_of_split_words_return_wit_3 : split_words_return_wit_3.
Proof. Admitted. 

Lemma proof_of_split_words_return_wit_4 : split_words_return_wit_4.
Proof. Admitted. 

