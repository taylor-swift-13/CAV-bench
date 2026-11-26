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
From SimpleC.EE.CAV.verify_20260708_08291624760_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.verify_20260708_08291624760_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p001_separate_paren_groups.
Local Open Scope sac.

Lemma proof_of_separate_paren_groups_entail_wit_1 : separate_paren_groups_entail_wit_1.
Proof.
  pre_process.
  assert (paren_scan_state_1 str_l 0 0 (-1) (@nil (list Z)))
    by apply paren_scan_state_1_initial.
  Exists (@nil Z) (@nil (list Z)).
  split_pure_spatial.
  - assert (PtrArray.undef_seg retval_3 0 0 |-- PtrArray.seg retval_3 0 0 nil).
    { sep_apply_r_atomic (proj2 (PtrArray.seg_empty retval_3 0 0)). entailer!. }
    sep_apply (PtrArray.undef_full_split_to_undef_seg retval_3 0 (retval + 1) ltac:(lia)).
    sep_apply_l_atomic H0.
    sep_apply (strncpy_undef_seg_empty_to_full_nil retval_3).
    unfold store_string.
    rewrite Zlength_nil.
    cancel (PtrArray.undef_seg retval_3 0 (string_length str_l + 1)).
    apply paren_rows_heap_1_nil.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  pre_process.
  subst out_size.
  assert (paren_scan_state_1 str_l (i + 1) (level + 1) start output_rows_2)
    by (apply (paren_scan_state_1_step_open_continue str_l i level start output_rows_2);
        auto; try lia).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  pre_process.
  subst out_size level start.
  assert (paren_scan_state_1 str_l (i + 1) 1 i output_rows_2)
    by (apply (paren_scan_state_1_step_open_start str_l i output_rows_2);
        auto; try lia).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  pre_process.
  subst out_size.
  assert (level = 1) by lia.
  assert (paren_scan_state_1 str_l i 1 start output_rows_2)
    by (apply (paren_scan_state_1_change_level str_l i level 1 start output_rows_2);
        auto; try lia).
  assert (Zlength (paren_payload_1 str_l start (i + 1)) = i - start + 1)
    by (apply Zlength_paren_payload_1; unfold string_length in *; lia).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - sep_apply (CharArray.undef_full_split_to_undef_seg retval 0 ((i - start) + 1 + 1));
      [unfold string_length in *; lia |].
    sep_apply (strncpy_undef_seg_empty_to_full_nil retval).
    rewrite (paren_payload_1_empty str_l start).
    cancel (CharArray.full retval 0 nil).
    cancel (CharArray.undef_seg retval 0 ((i - start) + 1 + 1)).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  pre_process.
  subst out_size level len ch.
  assert (paren_scan_state_1 str_l i 1 start output_rows_2) by auto.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - rewrite (paren_payload_1_step_offset_c_string str_l start k); try (unfold string_length in *; lia).
    cancel (CharArray.full row (k + 1) (paren_payload_1 str_l start (start + (k + 1)))).
    cancel (CharArray.undef_seg row (k + 1) (i - start + 1 + 1)).
    cancel (store_string paren_string_pre str_l).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  pre_process.
  subst out_size level len ch.
  assert (k = len) by lia.
  subst k.
  assert (paren_scan_state_1 str_l i 1 start output_rows_2) by auto.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - replace (start + len) with (i + 1) by lia.
    rewrite paren_row_1_unfold.
    cancel (CharArray.full row (len + 1) (paren_row_1 str_l start (i + 1))).
    cancel (CharArray.undef_seg row (len + 1) (len + 1)).
    cancel (store_string paren_string_pre str_l).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  pre_process.
  subst level start ch len.
  assert (paren_scan_state_1 str_l (i + 1) 0 (-1)
            (output_rows_2 ++ [paren_row_1 str_l start (i + 1)]))
    by (apply (paren_scan_state_1_step_close_finish str_l i start output_rows_2);
        auto; try (unfold string_length in *; lia)).
  Exists (output_ptrs_2 ++ [row]) (output_rows_2 ++ [paren_row_1 str_l start (i + 1)]).
  split_pure_spatial.
  - sep_apply (paren_rows_heap_1_app_single output_ptrs_2 output_rows_2 row
                 (paren_row_1 str_l start (i + 1))); [unfold string_length in *; lia |].
    cancel (paren_rows_heap_1 (output_ptrs_2 ++ [row])
             (output_rows_2 ++ [paren_row_1 str_l start (i + 1)])).
    cancel (PtrArray.seg data 0 (out_size + 1) (output_ptrs_2 ++ [row])).
    cancel (PtrArray.undef_seg data (out_size + 1) (string_length str_l + 1)).
    cancel (store_string paren_string_pre str_l).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (out_size + 1)).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof.
  pre_process.
  subst out_size.
  assert (paren_scan_state_1 str_l (i + 1) (level - 1) start output_rows_2)
    by (apply (paren_scan_state_1_step_close_continue str_l i level start output_rows_2);
        auto; try (unfold string_length in *; lia)).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof.
  pre_process.
  assert (Znth i (c_string str_l) 0 = 32)
    by (apply (valid_paren_input_1_space str_l i); auto; try (unfold string_length in *; lia)).
  subst out_size.
  assert (paren_scan_state_1 str_l (i + 1) level start output_rows_2)
    by (apply (paren_scan_state_1_step_space str_l i level start output_rows_2);
        auto; try (unfold string_length in *; lia)).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof.
  pre_process.
  subst out_size.
  assert (i = n) by lia.
  assert (level = 0)
    by (unfold paren_scan_state_1 in H25; destruct H25 as [_ [_ [Hlevel [_ [_ _]]]]];
        rewrite H0 in Hlevel; rewrite Hlevel;
        unfold paren_safe_input_1 in PreH22; destruct PreH22 as [_ [Hfin _]];
        unfold string_length in *; auto).
  assert (start = -1)
    by (unfold paren_scan_state_1 in H25; destruct H25 as [_ [_ [_ [Hstart [_ _]]]]];
        rewrite H0 in Hstart; rewrite Hstart;
        unfold paren_safe_input_1 in PreH22; destruct PreH22 as [_ [_ [Hfin _]]];
        unfold string_length in *; auto).
  assert (output_rows_2 = paren_output_rows_1 str_l)
    by (unfold paren_scan_state_1 in H25; destruct H25 as [_ [Hrows _]];
        rewrite H0 in Hrows; unfold paren_output_rows_1, paren_completed_rows_1 in *;
        unfold string_length in *; auto).
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel (data_at (&(out # "<anonymous struct>" ->ₛ "data")) data).
    cancel (data_at (&(out # "<anonymous struct>" ->ₛ "size")) (Zlength output_rows_2)).
    cancel (store_string paren_string_pre str_l).
    cancel (PtrArray.seg data 0 (Zlength output_rows_2) output_ptrs_2).
    cancel (PtrArray.undef_seg data (Zlength output_rows_2) (string_length str_l + 1)).
    cancel (paren_rows_heap_1 output_ptrs_2 output_rows_2).
    entailer!.
  - split_pures; dump_pre_spatial; auto.
Qed.
