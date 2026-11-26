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
From SimpleC.EE.CAV.verify_20260711_00420926298_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.verify_20260711_00420926298_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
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
  rewrite ?Zlength_nil.
  unfold store_string.
  subst retval.
  sep_apply (PtrArray.undef_full_to_undef_seg retval_3 (string_length str_l + 1)).
  simpl paren_rows_heap_1.
  rewrite PtrArray.seg_empty.
  entailer!.
  - apply paren_scan_state_1_initial.
  - unfold string_length; apply Zlength_nonneg.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  entailer!.
  - apply paren_scan_state_1_step_open_continue; try assumption; unfold string_length in *; lia.
  - apply (paren_scan_state_1_nonzero_start str_l i level start output_rows_2 PreH27 PreH1).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  subst level.
  assert (start = -1) by (apply (paren_scan_state_1_level0_start str_l i start output_rows_2); assumption).
  subst start.
  entailer!.
  apply paren_scan_state_1_step_open_start; try assumption; unfold string_length in *; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  unfold store_string.
  assert (Hstart : 0 <= start) by
    (apply (paren_scan_state_1_nonzero_start str_l i level start output_rows_2 PreH30); lia).
  replace (start + 0) with start by lia.
  rewrite paren_payload_1_empty.
  rewrite CharArray.full_empty.
  sep_apply (CharArray.undef_full_to_undef_seg retval ((i - start + 1) + 1)).
  entailer!.
  - rewrite (Zlength_paren_payload_1 str_l start (i + 1)) by (unfold string_length in *; lia). lia.
  - apply (paren_scan_state_1_change_level str_l i level 1 start output_rows_2 PreH30); lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  unfold store_string.
  assert (Hstart : 0 <= start) by
    (apply (paren_scan_state_1_nonzero_start str_l i 1 start output_rows_2 PreH27); lia).
  rewrite (paren_payload_1_step_offset_c_string str_l start k) by (unfold string_length in *; lia).
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  unfold store_string.
  assert (Hk : k = len) by lia.
  subst k.
  rewrite CharArray.undef_seg_empty.
  rewrite paren_row_1_unfold.
  replace (start + len) with (i + 1) by lia.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  pre_process.
  subst out_size n.
  unfold store_string.
  assert (Hlen : Zlength (paren_row_1 str_l start (i + 1)) = len + 1).
  { rewrite paren_row_1_unfold. rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite (Zlength_paren_payload_1 str_l start (i + 1)) by (unfold string_length in *; lia). lia. }
  rewrite <- Hlen.
  sep_apply (paren_rows_heap_1_app_single output_ptrs_2 output_rows_2 row (paren_row_1 str_l start (i + 1)));
    [ | lia ].
  Exists (app output_ptrs_2 (cons row nil))
         (app output_rows_2 (cons (paren_row_1 str_l start (i + 1)) nil)).
  rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil.
  entailer!.
  rewrite PreH15.
  apply paren_scan_state_1_step_close_finish.
  - exact PreH25.
  - lia.
  - rewrite PreH14 in PreH13; exact PreH13.
  - unfold string_length in *; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  assert (Hpos : 0 < level).
  { pose proof PreH25 as Hsafe0. unfold paren_safe_input_1 in Hsafe0.
    destruct Hsafe0 as [Hsafe _].
    specialize (Hsafe i ltac:(unfold string_length in *; lia) PreH2).
    pose proof PreH28 as HP. unfold paren_scan_state_1 in HP.
    destruct HP as [_ [_ [Hlev _]]]. lia. }
  assert (Hstart : 0 <= start) by
    (apply (paren_scan_state_1_nonzero_start str_l i level start output_rows_2 PreH28); lia).
  entailer!.
  apply paren_scan_state_1_step_close_continue; try assumption; unfold string_length in *; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  assert (Hspace: Znth i (c_string str_l) 0 = 32).
  { apply valid_paren_input_1_space; try assumption; unfold string_length in *; lia. }
  rewrite Hspace.
  entailer!.
  apply paren_scan_state_1_step_space; try assumption; unfold string_length in *; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  subst out_size n.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof.
  pre_process.
  assert (Hi : i = Zlength str_l) by (unfold string_length in *; lia).
  unfold paren_scan_state_1 in PreH25.
  destruct PreH25 as [Hb [Hrows [Hlev [Hstart [Hnn Hcases]]]]].
  pose proof PreH22 as Hsafe. unfold paren_safe_input_1 in Hsafe.
  destruct Hsafe as [_ [Hlev0 [Hstart0 Hspec]]].
  assert (Hlevel : level = 0) by (rewrite Hlev, Hi; exact Hlev0).
  assert (Hstartm1 : start = -1) by (rewrite Hstart, Hi; exact Hstart0).
  assert (Hrows_eq : output_rows_2 = paren_output_rows_1 str_l) by
    (rewrite Hrows; unfold paren_output_rows_1; rewrite Hi; reflexivity).
  rewrite Hrows_eq in PreH9.
  Exists output_ptrs_2 (paren_output_rows_1 str_l).
  subst level start.
  rewrite Hrows_eq.
  entailer!.
  all: unfold string_length in *; lia.
Qed.
