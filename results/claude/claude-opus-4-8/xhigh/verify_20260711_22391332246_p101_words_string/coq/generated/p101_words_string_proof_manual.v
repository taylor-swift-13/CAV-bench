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
From SimpleC.EE.CAV.verify_20260711_22391332246_p101_words_string Require Import p101_words_string_goal.
From SimpleC.EE.CAV.verify_20260711_22391332246_p101_words_string Require Import p101_words_string_proof_auto.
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
  pose proof (Zlength_nonneg str_l).
  assert (Hinit : split_scan_state_101 str_l 0 (-1) (@nil (list Z)))
    by apply split_scan_state_101_initial.
  Exists (@nil (list Z)) (@nil Z).
  unfold store_string.
  sep_apply PtrArray.undef_full_to_undef_seg.
  rewrite PtrArray.seg_empty.
  simpl (words_rows_heap_101 nil nil).
  unfold string_length in *.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Proof.
  pre_process.
  unfold store_string.
  unfold string_length in *.
  assert (Hstart : 0 <= start < i).
  { unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
  { apply (is_delim_z_101_true_32 str_l i); [ lia | exact PreH4 ]. }
  Exists rows_2 row_ptrs_2.
  replace (start + 0) with start by lia.
  rewrite word_payload_101_empty.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Proof.
  pre_process.
  unfold store_string.
  unfold string_length in *.
  assert (Hstart : 0 <= start < i).
  { unfold split_scan_state_101 in PreH18.
    destruct PreH18 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
  { apply (is_delim_z_101_true_44 str_l i); [ lia | exact PreH4 ]. }
  Exists rows_2 row_ptrs_2.
  replace (start + 0) with start by lia.
  rewrite word_payload_101_empty.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_3 : words_string_entail_wit_3.
Proof.
  pre_process.
  unfold store_string.
  unfold string_length in *.
  Exists rows_2 row_ptrs_2.
  rewrite (word_payload_101_step_offset_c_string str_l start k) by lia.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_4_1 : words_string_entail_wit_4_1.
Proof.
  pre_process.
  unfold store_string.
  unfold string_length in *.
  assert (Hk : k = len) by lia.
  assert (Hsk : start + k = i) by lia.
  assert (Hstate : split_scan_state_101 str_l (i + 1) (-1)
                     (rows_2 ++ (word_row_101 str_l start i :: nil))).
  { apply (split_scan_state_101_step_delim_nonempty str_l i start rows_2);
      [ exact PreH20 | lia | exact PreH21 | lia ]. }
  assert (Hzrow : Zlength (rows_2 ++ (word_row_101 str_l start i :: nil)) = out_size + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hzptr : Zlength (row_ptrs_2 ++ (w :: nil)) = out_size + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hwlen : k + 1 = Zlength (word_row_101 str_l start i)).
  { rewrite word_row_101_unfold, Zlength_app, Zlength_cons, Zlength_nil.
    rewrite (Zlength_word_payload_101 str_l start i) by lia. lia. }
  Exists (rows_2 ++ (word_row_101 str_l start i :: nil)) (row_ptrs_2 ++ (w :: nil)).
  rewrite Hsk.
  rewrite <- word_row_101_unfold.
  rewrite Hwlen.
  sep_apply (words_rows_heap_101_app_single row_ptrs_2 rows_2 w (word_row_101 str_l start i) PreH19).
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_4_2 : words_string_entail_wit_4_2.
Proof.
  pre_process.
  unfold string_length in *.
  assert (Hst : start = -1).
  { unfold split_scan_state_101 in PreH15.
    destruct PreH15 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  subst start.
  assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
  { apply (is_delim_z_101_true_32 str_l i); [ lia | exact PreH2 ]. }
  assert (Hstate : split_scan_state_101 str_l (i + 1) (-1) rows_2).
  { apply (split_scan_state_101_step_delim_empty str_l i rows_2);
      [ exact PreH15 | exact Hdelim | lia ]. }
  Exists rows_2 row_ptrs_2.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_4_3 : words_string_entail_wit_4_3.
Proof.
  pre_process.
  unfold string_length in *.
  assert (Hst : start = -1).
  { unfold split_scan_state_101 in PreH16.
    destruct PreH16 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  subst start.
  assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = true).
  { apply (is_delim_z_101_true_44 str_l i); [ lia | exact PreH2 ]. }
  assert (Hstate : split_scan_state_101 str_l (i + 1) (-1) rows_2).
  { apply (split_scan_state_101_step_delim_empty str_l i rows_2);
      [ exact PreH16 | exact Hdelim | lia ]. }
  Exists rows_2 row_ptrs_2.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_4_4 : words_string_entail_wit_4_4.
Proof.
  pre_process.
  unfold string_length in *.
  assert (Hst : start = -1).
  { unfold split_scan_state_101 in PreH16.
    destruct PreH16 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  subst start.
  assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = false).
  { apply (is_delim_z_101_false_from_neq str_l i); [ lia | exact PreH3 | exact PreH2 ]. }
  assert (Hstate : split_scan_state_101 str_l (i + 1) i rows_2).
  { apply (split_scan_state_101_step_nondelim_start str_l i rows_2);
      [ exact PreH16 | exact Hdelim | lia ]. }
  Exists rows_2 row_ptrs_2.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_4_5 : words_string_entail_wit_4_5.
Proof.
  pre_process.
  unfold string_length in *.
  assert (Hstart : 0 <= start < i).
  { unfold split_scan_state_101 in PreH16.
    destruct PreH16 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  assert (Hdelim : is_delim_z_101 (Znth i str_l 0) = false).
  { apply (is_delim_z_101_false_from_neq str_l i); [ lia | exact PreH3 | exact PreH2 ]. }
  assert (Hstate : split_scan_state_101 str_l (i + 1) start rows_2).
  { apply (split_scan_state_101_step_nondelim_continue str_l i start rows_2);
      [ exact PreH16 | lia | exact Hdelim | lia ]. }
  Exists rows_2 row_ptrs_2.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_5 : words_string_entail_wit_5.
Proof.
  pre_process.
  unfold store_string.
  unfold string_length in *.
  assert (Hin : i = n) by lia.
  subst i.
  assert (Hstart : 0 <= start < n).
  { unfold split_scan_state_101 in PreH16.
    destruct PreH16 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  Exists rows_2 row_ptrs_2.
  replace (start + 0) with start by lia.
  rewrite word_payload_101_empty.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_6 : words_string_entail_wit_6.
Proof.
  pre_process.
  unfold store_string.
  unfold string_length in *.
  Exists rows_2 row_ptrs_2.
  rewrite (word_payload_101_step_offset_c_string str_l start k) by lia.
  entailer!.
Qed.

Lemma proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Proof.
  pre_process.
  unfold store_string.
  rewrite <- PreH11.
  assert (Hn : n = Zlength str_l) by (rewrite PreH11; reflexivity).
  assert (Hk : k = len) by lia.
  assert (Hsk : start + k = n) by lia.
  assert (Hfinal : rows ++ (word_row_101 str_l start n :: nil) = words_output_rows_101 str_l).
  { rewrite Hn. apply split_scan_state_101_final_nonempty.
    - rewrite <- Hn. exact PreH19.
    - lia. }
  assert (Hspec : problem_101_spec_z str_l (rows ++ (word_row_101 str_l start n :: nil))).
  { rewrite Hfinal. apply problem_101_spec_z_words_output_rows_101. exact PreH13. }
  assert (Hzrow : Zlength (rows ++ (word_row_101 str_l start n :: nil)) = out_size + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hzptr : Zlength (row_ptrs ++ (w :: nil)) = out_size + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hwlen : k + 1 = Zlength (word_row_101 str_l start n)).
  { rewrite word_row_101_unfold, Zlength_app, Zlength_cons, Zlength_nil.
    rewrite (Zlength_word_payload_101 str_l start n) by lia. lia. }
  Exists (row_ptrs ++ (w :: nil)) (rows ++ (word_row_101 str_l start n :: nil)) data_2.
  rewrite Hsk.
  rewrite <- word_row_101_unfold.
  rewrite Hwlen.
  rewrite Hzrow.
  sep_apply (words_rows_heap_101_app_single row_ptrs rows w (word_row_101 str_l start n) PreH18).
  entailer!.
Qed.

Lemma proof_of_words_string_return_wit_2 : words_string_return_wit_2.
Proof.
  pre_process.
  unfold store_string.
  rewrite <- PreH7.
  assert (Hn : n = Zlength str_l) by (rewrite PreH7; reflexivity).
  assert (Hin : i = n) by lia.
  subst i.
  assert (Hst : start = -1).
  { unfold split_scan_state_101 in PreH14.
    destruct PreH14 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  subst start.
  assert (Hfinal : rows = words_output_rows_101 str_l).
  { apply split_scan_state_101_final_empty.
    rewrite <- Hn. exact PreH14. }
  assert (Hspec : problem_101_spec_z str_l rows).
  { rewrite Hfinal. apply problem_101_spec_z_words_output_rows_101. exact PreH9. }
  assert (Hbound : Zlength rows <= n + 1).
  { rewrite Hfinal, Hn. apply Zlength_words_output_rows_101_le. }
  assert (Hos : out_size = Zlength rows) by lia.
  rewrite Hos.
  Exists row_ptrs rows data_2.
  entailer!.
Qed.

Lemma proof_of_words_string_partial_solve_wit_4_pure_split_goal_1 : words_string_partial_solve_wit_4_pure_split_goal_1.
Proof.
  pre_process.
  assert (Hstart : start < i).
  { unfold split_scan_state_101 in PreH28.
    destruct PreH28 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_words_string_partial_solve_wit_4_pure : words_string_partial_solve_wit_4_pure.
Proof.
  pre_process.
  assert (Hstart : start < i).
  { unfold split_scan_state_101 in PreH15.
    destruct PreH15 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  unfold string_length in *.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_words_string_partial_solve_wit_5_pure_split_goal_1 : words_string_partial_solve_wit_5_pure_split_goal_1.
Proof.
  pre_process.
  assert (Hstart : start < i).
  { unfold split_scan_state_101 in PreH29.
    destruct PreH29 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_words_string_partial_solve_wit_5_pure : words_string_partial_solve_wit_5_pure.
Proof.
  pre_process.
  assert (Hstart : start < i).
  { unfold split_scan_state_101 in PreH16.
    destruct PreH16 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  unfold string_length in *.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_words_string_partial_solve_wit_9_pure_split_goal_1 : words_string_partial_solve_wit_9_pure_split_goal_1.
Proof.
  pre_process.
  assert (Hin : i = n) by lia.
  assert (Hstart : start < n).
  { unfold split_scan_state_101 in PreH25.
    destruct PreH25 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_words_string_partial_solve_wit_9_pure : words_string_partial_solve_wit_9_pure.
Proof.
  pre_process.
  assert (Hin : i = n) by lia.
  assert (Hstart : start < n).
  { unfold split_scan_state_101 in PreH14.
    destruct PreH14 as [_ [_ [[_ Hb]|[Hs _]]]]; lia. }
  unfold string_length in *.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.
