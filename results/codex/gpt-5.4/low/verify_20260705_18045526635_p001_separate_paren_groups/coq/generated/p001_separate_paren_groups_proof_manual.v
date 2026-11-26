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
From SimpleC.EE.CAV.verify_20260705_18045526635_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.verify_20260705_18045526635_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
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
  Exists nil nil.
  split_pure_spatial.
  - sep_apply paren_rows_heap_1_nil.
    cancel.
  - entailer!.
    apply paren_scan_state_1_initial.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    apply paren_scan_state_1_step_open_continue; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    apply paren_scan_state_1_step_open_start; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    apply paren_scan_state_1_change_level with (level := 1).
    + apply paren_scan_state_1_change_level with (level := level).
      * exact PreH30.
      * lia.
    + symmetry. apply paren_scan_state_1_step_close_finish; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    rewrite paren_payload_1_step_offset_c_string; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold paren_row_1.
    rewrite paren_payload_c_string_1.
    f_equal.
    rewrite <- app_assoc.
    rewrite paren_payload_1_step by lia.
    reflexivity.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  pre_process.
  Exists (output_ptrs_2 ++ row :: nil) (output_rows_2 ++ paren_row_1 str_l start (i + 1) :: nil).
  split_pure_spatial.
  - sep_apply (paren_rows_heap_1_app_single output_ptrs_2 output_rows_2 row
      (paren_row_1 str_l start (i + 1))); try lia.
    cancel.
  - entailer!.
    apply paren_scan_state_1_step_close_finish; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    apply paren_scan_state_1_step_close_continue; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    apply valid_paren_input_1_space; try lia; auto.
    apply paren_scan_state_1_step_space; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
Qed.
