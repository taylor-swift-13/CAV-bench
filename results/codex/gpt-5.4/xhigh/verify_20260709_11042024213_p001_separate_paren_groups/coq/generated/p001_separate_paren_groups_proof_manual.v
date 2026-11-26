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
From SimpleC.EE.CAV.verify_20260709_11042024213_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.verify_20260709_11042024213_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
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
  right.
  pre_process.
  Exists nil.
  Exists nil.
  split_pure_spatial.
  - rewrite PreH3.
    sep_apply (PtrArray.undef_full_to_undef_seg retval_3 (string_length str_l + 1)).
    rewrite PtrArray.seg_empty.
    simpl.
    entailer!.
  - split_pures; dump_pre_spatial; simpl; auto; try lia; try apply paren_scan_state_1_initial.
    rewrite PreH3.
    apply Zlength_nonneg.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  right.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  - rewrite PreH12.
    entailer!.
  - eapply paren_scan_state_1_step_open_continue; eauto.
    unfold string_length in *.
    lia.
  - eapply paren_scan_state_1_nonzero_start; eauto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  right.
  pre_process.
  assert (Hstart : start = -1).
  {
    rewrite PreH2 in PreH28.
    eapply (paren_scan_state_1_level0_start str_l i start output_rows_2).
    exact PreH28.
  }
  subst start.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  - rewrite PreH12.
    entailer!.
  - replace (level + 1) with 1 by lia.
    eapply paren_scan_state_1_step_open_start.
    + rewrite PreH2 in PreH28.
      exact PreH28.
    + exact PreH3.
    + unfold string_length in *.
      lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  right.
  pre_process.
  assert (Hlevel : level = 1) by lia.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  - rewrite PreH14.
    entailer!.
  - replace (i - start + 1) with ((i + 1) - start) by lia.
    eapply Zlength_paren_payload_1.
    + assert (0 <= start) by (eapply paren_scan_state_1_nonzero_start; eauto; lia).
      lia.
    + unfold string_length in *.
      lia.
  - eapply paren_scan_state_1_change_level; [exact PreH30 | exact Hlevel].
  - eapply paren_scan_state_1_nonzero_start; eauto; lia.
  - replace (start + 0) with start by lia.
    apply paren_payload_1_empty.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  right.
  pre_process.
  Exists output_rows_2.
  entailer!.
  symmetry.
  eapply paren_payload_1_step_offset_c_string.
  - exact PreH16.
  - exact PreH19.
  - unfold string_length in *.
    lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  right.
  pre_process.
  assert (Hk : k = len) by lia.
  subst k.
  Exists output_rows_2.
  rewrite paren_row_1_unfold.
  replace (start + len) with (i + 1) by lia.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  right.
  pre_process.
  subst level.
  assert (Hch : Znth i (c_string str_l) 0 = 41).
  {
    rewrite <- PreH14.
    exact PreH13.
  }
  Exists (output_rows_2 +:: paren_row_1 str_l start (i + 1)).
  entailer!.
  - assert (Hz : Zlength (paren_payload_1 str_l start (i + 1)) = (i + 1) - start).
    {
      eapply Zlength_paren_payload_1; [lia | unfold string_length in *; lia].
    }
    replace (len + 1) with (Zlength (paren_row_1 str_l start (i + 1))).
    + assert (Hlen' : Zlength output_ptrs_2 = Zlength output_rows_2) by lia.
      sep_apply (paren_rows_heap_1_app_single output_ptrs_2 output_rows_2 row (paren_row_1 str_l start (i + 1)) Hlen').
      entailer!.
    + rewrite paren_row_1_unfold, Zlength_app, Zlength_cons, Zlength_nil, Hz.
      change (i + 1 - start + 1 = len + 1).
      lia.
  - eapply paren_scan_state_1_step_close_finish; [exact PreH25 | lia | exact Hch |].
    unfold string_length in *.
    lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH12.
    lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH11.
    lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof.
  right.
  pre_process.
  assert (Hlevel_pos : 0 < level).
  {
    unfold paren_safe_input_1 in PreH26.
    destruct PreH26 as [Hsafe _].
    assert (Hi : 0 <= i < Zlength str_l) by (unfold string_length in *; lia).
    specialize (Hsafe i Hi PreH3).
    unfold paren_scan_state_1 in PreH29.
    lia.
  }
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  - rewrite PreH13.
    entailer!.
  - eapply paren_scan_state_1_step_close_continue; eauto.
    unfold string_length in *.
    lia.
  - eapply paren_scan_state_1_nonzero_start; eauto.
    lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof.
  right.
  pre_process.
  assert (Hi : 0 <= i < Zlength str_l) by (unfold string_length in *; lia).
  assert (Hch : Znth i (c_string str_l) 0 = 32).
  { eapply valid_paren_input_1_space; eauto. }
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  - rewrite PreH12.
    entailer!.
  - eapply paren_scan_state_1_step_space; eauto.
    unfold string_length in *.
    lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof.
  right.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  rewrite PreH9, PreH4.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof.
  right.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  rewrite PreH10, PreH4.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof.
  right.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  rewrite PreH9, PreH4.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof.
  right.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  rewrite PreH9, PreH4.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof.
  right.
  pre_process.
  assert (Hi : i = n) by lia.
  subst i.
  unfold paren_scan_state_1 in PreH26.
  destruct PreH26 as [_ [Hrows [Hlevel [Hstart [_ _]]]]].
  unfold paren_safe_input_1 in PreH23.
  destruct PreH23 as [Hsafe [Hlevel0 [Hstartm1 Hspec]]].
  rewrite PreH5 in Hrows.
  unfold paren_output_rows_1, string_length in Hrows.
  rewrite Hrows in PreH10.
  assert (Hlevel' : level = 0).
  {
    rewrite PreH5 in Hlevel.
    unfold string_length in Hlevel.
    rewrite Hlevel0 in Hlevel.
    exact Hlevel.
  }
  assert (Hstart' : start = -1).
  {
    rewrite PreH5 in Hstart.
    unfold string_length in Hstart.
    rewrite Hstartm1 in Hstart.
    exact Hstart.
  }
  Exists output_ptrs_2.
  split_pure_spatial.
  - rewrite Hrows.
    unfold paren_output_rows_1.
    entailer!.
  - rewrite Hrows, Hlevel', Hstart'.
    split_pures; dump_pre_spatial;
      unfold paren_output_rows_1, string_length, paren_safe_input_1 in *;
      auto; try lia.
Qed.
