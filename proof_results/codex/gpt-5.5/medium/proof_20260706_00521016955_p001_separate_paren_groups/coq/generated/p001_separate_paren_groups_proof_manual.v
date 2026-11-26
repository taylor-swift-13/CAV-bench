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
From SimpleC.EE.CAV.proof_20260706_00521016955_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.proof_20260706_00521016955_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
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
  Exists (@nil Z) (@nil (list Z)).
  rewrite PreH3.
  unfold store_string.
  sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 (string_length str_l + 1)).
  split_pure_spatial.
  - simpl.
    rewrite Zlength_nil.
    rewrite (PtrArray.seg_empty retval_3 0 0).
    cancel.
    entailer!.
  - pose proof (string_length_nonneg str_l).
    split_pures; dump_pre_spatial; try rewrite Zlength_nil;
      try solve [exact (paren_scan_state_1_initial str_l) | lia | assumption].
Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  rewrite PreH11, PreH6.
  unfold store_string.
  split_pure_spatial.
  - entailer!.
  - pose proof (string_length_nonneg str_l).
    pose proof (paren_scan_state_1_nonzero_start str_l i level start output_rows_2 PreH27 PreH1).
    split_pures; dump_pre_spatial; try lia; try assumption.
    apply paren_scan_state_1_step_open_continue; try assumption;
      unfold string_length in *; lia.
Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  rewrite PreH11, PreH6.
  unfold store_string.
  split_pure_spatial.
  - entailer!.
  - pose proof (string_length_nonneg str_l) as Hstrlen.
    assert (Hstate0 : paren_scan_state_1 str_l i 0 start output_rows_2).
    { eapply paren_scan_state_1_change_level; eauto. }
    pose proof (paren_scan_state_1_level0_start str_l i start output_rows_2 Hstate0) as Hstart.
    subst start.
    split_pures; dump_pre_spatial; try lia; try assumption.
    eapply paren_scan_state_1_change_level.
    + apply paren_scan_state_1_step_open_start; try assumption;
        unfold string_length in *; lia.
    + lia.
Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  rewrite PreH14, PreH9.
  unfold store_string.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (((i - start) + 1) + 1)).
  replace (start + 0) with start by lia.
  rewrite paren_payload_1_empty.
  split_pure_spatial.
  - rewrite (CharArray.full_empty retval 0).
    cancel.
    entailer!.
  - assert (Hlevel1 : level = 1) by lia.
    assert (Hstate1 : paren_scan_state_1 str_l i 1 start output_rows_2).
    { eapply paren_scan_state_1_change_level; eauto. }
    pose proof (paren_scan_state_1_nonzero_start str_l i level start output_rows_2 PreH30 ltac:(lia)) as Hstart_nonneg.
    split_pures; dump_pre_spatial; try lia; try assumption.
    replace (i - start + 1) with ((i + 1) - start) by lia.
    apply Zlength_paren_payload_1; unfold string_length in *; lia.
Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  rewrite PreH11, PreH5.
  unfold store_string.
  assert (Hstep :
    paren_payload_1 str_l start (start + (k + 1)) =
    List.app (paren_payload_1 str_l start (start + k))
      (cons (Znth (start + k) (c_string str_l) 0) nil)).
  { apply paren_payload_1_step_offset_c_string; unfold string_length in *; lia. }
  rewrite <- Hstep.
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  rewrite PreH11, PreH5.
  assert (Hk : k = len) by lia.
  subst k.
  unfold store_string.
  rewrite (CharArray.undef_seg_empty row (len + 1)).
  replace (start + len) with (i + 1) by lia.
  rewrite <- (paren_row_1_unfold str_l start (i + 1)).
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  pre_process.
  Exists (List.app output_ptrs_2 (cons row nil))
         (List.app output_rows_2 (cons (paren_row_1 str_l start (i + 1)) nil)).
  unfold store_string.
  replace (len + 1) with (Zlength (paren_row_1 str_l start (i + 1))).
  sep_apply (paren_rows_heap_1_app_single output_ptrs_2 output_rows_2 row
    (paren_row_1 str_l start (i + 1))).
  split_pure_spatial.
  - cancel.
    entailer!.
  - split_pures; dump_pre_spatial; try lia; try assumption;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    eapply paren_scan_state_1_change_level.
    + apply (paren_scan_state_1_step_close_finish str_l i start output_rows_2).
      * exact PreH25.
      * lia.
      * transitivity ch; [symmetry; exact PreH14 | exact PreH13].
      * unfold string_length in *; lia.
    + lia.
  - rewrite paren_row_1_unfold, Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Zlength_paren_payload_1; unfold string_length in *; lia.
Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof. pre_process; try solve [entailer! | cancel]. Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof. pre_process; try solve [entailer! | cancel]. Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof. pre_process; try solve [entailer! | cancel]. Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof. pre_process; try solve [entailer! | cancel]. Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof. pre_process; try solve [entailer! | cancel]. Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof. pre_process; try solve [entailer! | cancel]. Qed. 

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof. pre_process; try solve [entailer! | cancel]. Qed. 
