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
From SimpleC.EE.CAV.verify_20260707_20331832185_p101_words_string Require Import p101_words_string_goal.
From SimpleC.EE.CAV.verify_20260707_20331832185_p101_words_string Require Import p101_words_string_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p101_words_string.
Local Open Scope sac.

Lemma proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  assert (Hslen: 0 <= string_length str_l) by (unfold string_length; apply Zlength_nonneg).
  assert (Hscan: split_scan_state_101 str_l 0 (-1) (@nil (list Z)))
    by apply split_scan_state_101_initial.
  assert (Hnil: PtrArray.undef_seg retval_3 0 0 |-- PtrArray.seg retval_3 0 0 nil).
  { rewrite PtrArray.undef_seg_empty.
    rewrite (PtrArray.seg_empty retval_3 0 0) by lia.
    entailer!. }
  Exists (@nil Z) (@nil (list Z)).
  split_pure_spatial.
  - change (Zlength nil) with 0.
    sep_apply_l_atomic (PtrArray.undef_full_split_to_undef_seg retval_3 0 (string_length str_l + 1)); [entailer!; lia |].
    unfold store_string.
    sep_apply_l_atomic Hnil.
    cancel.
    apply words_rows_heap_101_nil.
  - split_pures; dump_pre_spatial; auto.
    all: try lia.
Qed.

Lemma proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Proof.
  pre_process.
  subst out_size n.
  assert (is_delim_z_101 (Znth i (c_string str_l) 0) = true).
  { replace (Znth i (c_string str_l) 0) with (Znth i str_l 0).
    - apply (is_delim_z_101_true_44 str_l i); auto; unfold string_length in *; lia.
    - symmetry; apply c_string_Znth_before_101; unfold string_length in *; lia. }
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
    all: try lia.
Qed.

Lemma proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Proof.
  pre_process.
  subst out_size n.
  assert (is_delim_z_101 (Znth i (c_string str_l) 0) = true).
  { replace (Znth i (c_string str_l) 0) with (Znth i str_l 0).
    - apply (is_delim_z_101_true_32 str_l i); auto; unfold string_length in *; lia.
    - symmetry; apply c_string_Znth_before_101; unfold string_length in *; lia. }
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
    all: try lia.
Qed.

Lemma proof_of_words_string_entail_wit_4 : words_string_entail_wit_4.
Proof.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  - replace (start + 0) with start by lia.
    rewrite word_payload_101_empty.
    rewrite CharArray.full_empty.
    sep_apply CharArray.undef_full_to_undef_seg.
    cancel. entailer!.
  - rewrite Zlength_word_payload_101; unfold string_length in *; lia.
Qed.

Lemma proof_of_words_string_entail_wit_5 : words_string_entail_wit_5.
Proof.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  rewrite (word_payload_101_step_offset_c_string str_l start k);
    try (unfold string_length in *; lia).
  cancel. entailer!.
  unfold c_string, naive_C_Rules.c_string in *.
  cancel. entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_6 : words_string_entail_wit_6.
Proof.
  pre_process.
  subst out_size.
  assert (k = len) by lia.
  subst k.
  assert (start + len = i) by lia.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  replace (start + len) with i by lia.
  rewrite word_row_101_unfold.
  rewrite CharArray.undef_seg_empty.
  unfold store_string.
  cancel. entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_7 : words_string_entail_wit_7.
Proof.
  pre_process.
  subst out_size.
  assert (split_scan_state_101 str_l (i + 1) (-1)
            (output_rows_2 ++ (word_row_101 str_l start i) :: nil))
    by (apply (split_scan_state_101_step_delim_nonempty str_l i start output_rows_2);
        auto; unfold string_length in *; lia).
  Exists (output_ptrs_2 ++ w :: nil) (output_rows_2 ++ (word_row_101 str_l start i) :: nil).
  split_pure_spatial.
  - sep_apply (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w
                 (word_row_101 str_l start i)); [unfold string_length in *; lia |].
    cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_8_1 : words_string_entail_wit_8_1.
Proof.
  pre_process.
  subst out_size.
  assert (start = -1) by lia.
  assert (is_delim_z_101 (Znth i (c_string str_l) 0) = true)
    by (apply (is_delim_z_101_true_44 str_l i); auto; unfold string_length in *; lia).
  assert (split_scan_state_101 str_l (i + 1) (-1) output_rows_2)
    by (apply (split_scan_state_101_step_delim_empty str_l i output_rows_2);
        auto; unfold string_length in *; lia).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_8_2 : words_string_entail_wit_8_2.
Proof.
  pre_process.
  subst out_size.
  assert (start = -1) by lia.
  assert (is_delim_z_101 (Znth i (c_string str_l) 0) = true)
    by (apply (is_delim_z_101_true_32 str_l i); auto; unfold string_length in *; lia).
  assert (split_scan_state_101 str_l (i + 1) (-1) output_rows_2)
    by (apply (split_scan_state_101_step_delim_empty str_l i output_rows_2);
        auto; unfold string_length in *; lia).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_9 : words_string_entail_wit_9.
Proof.
  pre_process.
  subst out_size.
  assert (start = -1) by lia.
  assert (is_delim_z_101 (Znth i (c_string str_l) 0) = false).
  { replace (Znth i (c_string str_l) 0) with (Znth i str_l 0).
    - apply (is_delim_z_101_false_from_neq str_l i); auto; unfold string_length in *; lia.
    - symmetry; apply c_string_Znth_before_101; unfold string_length in *; lia. }
  assert (split_scan_state_101 str_l (i + 1) i output_rows_2)
    by (apply (split_scan_state_101_step_nondelim_start str_l i output_rows_2);
        auto; unfold string_length in *; lia).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_10 : words_string_entail_wit_10.
Proof.
  pre_process.
  subst out_size.
  assert (is_delim_z_101 (Znth i (c_string str_l) 0) = false).
  { replace (Znth i (c_string str_l) 0) with (Znth i str_l 0).
    - apply (is_delim_z_101_false_from_neq str_l i); auto; unfold string_length in *; lia.
    - symmetry; apply c_string_Znth_before_101; unfold string_length in *; lia. }
  assert (split_scan_state_101 str_l (i + 1) start output_rows_2)
    by (apply (split_scan_state_101_step_nondelim_continue str_l i start output_rows_2);
        auto; unfold string_length in *; lia).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_11_1 : words_string_entail_wit_11_1.
Proof.
  pre_process.
  Exists 0 output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_11_2 : words_string_entail_wit_11_2.
Proof.
  pre_process.
  Exists 0 output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_11_3 : words_string_entail_wit_11_3.
Proof.
  pre_process.
  Exists 0 output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_11_4 : words_string_entail_wit_11_4.
Proof.
  pre_process.
  Exists 0 output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_12 : words_string_entail_wit_12.
Proof.
  pre_process.
  subst out_size.
  assert (i = n) by lia.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_13 : words_string_entail_wit_13.
Proof.
  pre_process.
  subst out_size.
  Exists 0 output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_14 : words_string_entail_wit_14.
Proof.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
    rewrite Zlength_word_payload_101; unfold string_length in *; lia.
Qed.

Lemma proof_of_words_string_entail_wit_15 : words_string_entail_wit_15.
Proof.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - rewrite (word_payload_101_step_offset_c_string str_l start k);
      try (unfold string_length in *; lia).
    cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_16 : words_string_entail_wit_16.
Proof.
  pre_process.
  subst out_size.
  assert (k = len) by lia.
  subst k.
  assert (start + len = n) by lia.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - replace (start + len) with n by lia.
    rewrite word_row_101_unfold.
    cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_17_split_goal_1 : words_string_entail_wit_17_split_goal_1.
Proof.
  pre_process.
  apply problem_101_spec_z_words_output_rows_101.
  unfold valid_words_input_101, valid_words_char_101 in *.
  intros i0 Hi0.
  pose proof (PreH18 i0 Hi0).
  lia.
Qed.

Lemma proof_of_words_string_entail_wit_17_split_goal_2 : words_string_entail_wit_17_split_goal_2.
Proof.
  pre_process.
  assert (output_rows_2 ++ (word_row_101 str_l start n) :: nil = words_output_rows_101 str_l).
  { apply (split_scan_state_101_final_nonempty str_l start output_rows_2);
      auto; unfold string_length in *; lia. }
  rewrite <- H.
  apply split_scan_state_101_step_delim_nonempty with (i := n - 1) (start := start);
    auto; unfold string_length in *; try lia.
  replace (n - 1 + 1) with n by lia.
  auto.
Qed.

Lemma proof_of_words_string_entail_wit_17_split_goal_3 : words_string_entail_wit_17_split_goal_3.
Proof.
  pre_process.
  rewrite Zlength_app.
  rewrite Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_words_string_entail_wit_17_split_goal_4 : words_string_entail_wit_17_split_goal_4.
Proof.
  pre_process.
  assert (output_rows_2 ++ (word_row_101 str_l start n) :: nil = words_output_rows_101 str_l).
  { apply (split_scan_state_101_final_nonempty str_l start output_rows_2);
      auto; unfold string_length in *; lia. }
  assert (Zlength (words_output_rows_101 str_l) = out_size + 1).
  { rewrite <- H.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia. }
  lia.
Qed.

Lemma proof_of_words_string_entail_wit_17_split_goal_spatial : words_string_entail_wit_17_split_goal_spatial.
Proof.
  pre_process.
  assert (output_rows_2 ++ (word_row_101 str_l start n) :: nil = words_output_rows_101 str_l).
  { apply (split_scan_state_101_final_nonempty str_l start output_rows_2);
      auto; unfold string_length in *; lia. }
  rewrite <- H.
  sep_apply (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w
               (word_row_101 str_l start n)); [lia |].
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_17 : words_string_entail_wit_17.
Proof.
  pre_process.
  subst out_size start.
  Exists (output_ptrs_2 ++ w :: nil) (words_output_rows_101 str_l).
  split_pure_spatial.
  - sep_apply (words_rows_heap_101_app_single output_ptrs_2 output_rows_2 w
               (word_row_101 str_l start n)); [unfold string_length in *; lia |].
    cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
    + apply problem_101_spec_z_words_output_rows_101.
      unfold valid_words_input_101, valid_words_char_101 in *.
      intros i0 Hi0.
      pose proof (PreH16 i0 Hi0).
      lia.
    + apply (split_scan_state_101_final_nonempty str_l start output_rows_2);
        auto; unfold string_length in *; lia.
    + rewrite Zlength_app; rewrite Zlength_cons, Zlength_nil; lia.
    + assert (output_rows_2 ++ (word_row_101 str_l start n) :: nil = words_output_rows_101 str_l).
      { apply (split_scan_state_101_final_nonempty str_l start output_rows_2);
          auto; unfold string_length in *; lia. }
      rewrite <- H.
      rewrite Zlength_app; rewrite Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_words_string_entail_wit_18_split_goal_1 : words_string_entail_wit_18_split_goal_1.
Proof.
  pre_process.
  apply problem_101_spec_z_words_output_rows_101.
  unfold valid_words_input_101, valid_words_char_101 in *.
  intros i0 Hi0.
  pose proof (PreH18 i0 Hi0).
  lia.
Qed.

Lemma proof_of_words_string_entail_wit_18_split_goal_2 : words_string_entail_wit_18_split_goal_2.
Proof.
  pre_process.
  assert (output_rows_2 = words_output_rows_101 str_l).
  { apply (split_scan_state_101_final_empty str_l output_rows_2);
      auto; unfold string_length in *; lia. }
  rewrite H.
  apply split_scan_state_101_initial.
Qed.

Lemma proof_of_words_string_entail_wit_18_split_goal_3 : words_string_entail_wit_18_split_goal_3.
Proof.
  pre_process.
  assert (output_rows_2 = words_output_rows_101 str_l).
  { apply (split_scan_state_101_final_empty str_l output_rows_2);
      auto; unfold string_length in *; lia. }
  rewrite H.
  lia.
Qed.

Lemma proof_of_words_string_entail_wit_18_split_goal_spatial : words_string_entail_wit_18_split_goal_spatial.
Proof.
  pre_process.
  assert (output_rows_2 = words_output_rows_101 str_l).
  { apply (split_scan_state_101_final_empty str_l output_rows_2);
      auto; unfold string_length in *; lia. }
  rewrite H.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_18 : words_string_entail_wit_18.
Proof.
  pre_process.
  subst out_size.
  assert (start = -1) by lia.
  assert (output_rows_2 = words_output_rows_101 str_l).
  { apply (split_scan_state_101_final_empty str_l output_rows_2);
      auto; unfold string_length in *; lia. }
  Exists output_ptrs_2 (words_output_rows_101 str_l).
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
    + apply problem_101_spec_z_words_output_rows_101.
      unfold valid_words_input_101, valid_words_char_101 in *.
      intros i0 Hi0.
      pose proof (PreH15 i0 Hi0).
      lia.
    + rewrite H. apply split_scan_state_101_initial.
    + rewrite H. lia.
Qed.

Lemma proof_of_words_string_entail_wit_19_1 : words_string_entail_wit_19_1.
Proof.
  pre_process.
  Exists 0 0 output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_19_2 : words_string_entail_wit_19_2.
Proof.
  pre_process.
  Exists 0 0 output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_words_string_entail_wit_3 : words_string_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.
