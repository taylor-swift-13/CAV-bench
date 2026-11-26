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
From SimpleC.EE.CAV.verify_20260705_1804546536_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.verify_20260705_1804546536_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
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
  left.
  intros.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  split_pure_spatial.
  - rewrite Zlength_nil.
    unfold store_string.
    sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 (retval + 1)).
    replace (retval + 1) with (string_length str_l + 1) by lia.
    rewrite PtrArray.seg_empty.
    unfold paren_rows_heap_1.
    cancel.
    entailer!.
  - rewrite Zlength_nil.
    split_pures; try solve [dump_pre_spatial; try lia; auto].
    + dump_pre_spatial.
      rewrite PreH3.
      apply string_length_nonneg.
    + dump_pre_spatial.
      apply paren_scan_state_1_initial.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  left.
  intros.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH11.
    rewrite <- PreH6.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto;
      try (eapply paren_scan_state_1_nonzero_start; eauto);
      try (eapply paren_scan_state_1_step_open_continue; eauto;
           unfold string_length in *; lia).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  left.
  intros.
  assert (Hstate0 : paren_scan_state_1 str_l i 0 start output_rows_2)
    by (subst level; exact PreH27).
  pose proof (paren_scan_state_1_level0_start _ _ _ _ Hstate0) as Hstart0.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH11.
    rewrite <- PreH6.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto;
      try (subst level start;
           eapply paren_scan_state_1_step_open_start; eauto;
           unfold string_length in *; lia).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  right.
  intros.
  assert (Hlevel1 : level = 1) by lia.
  assert (Hstate1 : paren_scan_state_1 str_l i 1 start output_rows_2)
    by (subst level; exact PreH30).
  assert (Hstart0 : 0 <= start)
    by (eapply paren_scan_state_1_nonzero_start; eauto; lia).
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH14.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto; try exact Hstate1.
    + rewrite Z.add_0_r.
      apply paren_payload_1_empty.
    + replace (i - start + 1) with (i + 1 - start) by lia.
      eapply Zlength_paren_payload_1; unfold string_length in *; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  right.
  intros.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto; try exact PreH27.
    symmetry.
    apply paren_payload_1_step_offset_c_string; unfold string_length in *; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  right.
  intros.
  Exists output_rows_2.
  split_pure_spatial.
  - assert (Hk : k = len) by lia.
    subst k.
    rewrite paren_row_1_unfold.
    replace (start + len) with (i + 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto; try exact PreH28.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  right.
  intros.
  assert (Hstate_next :
    paren_scan_state_1 str_l (i + 1) 0 (-1)
      (List.app output_rows_2
        (cons (paren_row_1 str_l start (i + 1)) nil))).
  {
    assert (Hstart_bounds : 0 <= start <= i) by lia.
    assert (Hch : Znth i (c_string str_l) 0 = 41) by congruence.
    assert (Hi : i < Zlength str_l) by (unfold string_length in *; lia).
    exact (paren_scan_state_1_step_close_finish
      str_l i start output_rows_2 PreH25 Hstart_bounds Hch Hi).
  }
  Exists (List.app output_rows_2
    (cons (paren_row_1 str_l start (i + 1)) nil)).
  split_pure_spatial.
  - assert (Hrow_len :
      Zlength (paren_row_1 str_l start (i + 1)) = len + 1).
    {
      rewrite paren_row_1_unfold.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      unfold paren_payload_1.
      rewrite Zlength_sublist by (unfold string_length in *; split; lia).
      lia.
    }
    replace (len + 1) with
      (Zlength (paren_row_1 str_l start (i + 1))) by lia.
    sep_apply_l_atomic
      (paren_rows_heap_1_app_single output_ptrs_2 output_rows_2 row
        (paren_row_1 str_l start (i + 1))).
    + dump_pre_spatial. lia.
    + entailer!.
  - subst level.
    repeat rewrite Zlength_app.
    repeat rewrite Zlength_cons.
    repeat rewrite Zlength_nil.
    split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof.
  right.
  intros.
  assert (Hstate_next :
    paren_scan_state_1 str_l (i + 1) (level - 1) start output_rows_2).
  {
    eapply paren_scan_state_1_step_close_continue; eauto;
      unfold string_length in *; lia.
  }
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH13.
    cancel.
  - assert (Hlevel_pos : 0 < level).
    {
      unfold paren_safe_input_1 in PreH26.
      destruct PreH26 as [Hsafe _].
      specialize (Hsafe i ltac:(unfold string_length in *; lia) PreH3).
      unfold paren_scan_state_1 in PreH29.
      lia.
    }
    split_pures; dump_pre_spatial; try lia; auto;
      try exact Hstate_next;
      try (eapply paren_scan_state_1_nonzero_start; eauto; lia).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof.
  right.
  intros.
  assert (Hspace : Znth i (c_string str_l) 0 = 32).
  {
    eapply valid_paren_input_1_space; eauto.
    unfold string_length in *; lia.
  }
  assert (Hstate_next :
    paren_scan_state_1 str_l (i + 1) level start output_rows_2).
  {
    eapply paren_scan_state_1_step_space; eauto;
      unfold string_length in *; lia.
  }
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH12.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto; try exact Hstate_next.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof.
  right.
  intros.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH9.
    rewrite <- PreH4.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof.
  right.
  intros.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH10.
    rewrite <- PreH4.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof.
  right.
  intros.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH9.
    rewrite <- PreH4.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof.
  right.
  intros.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - rewrite <- PreH9.
    rewrite <- PreH4.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof.
  right.
  intros.
  assert (Hi : i = string_length str_l) by lia.
  assert (Hrows : output_rows_2 = paren_output_rows_1 str_l).
  {
    unfold paren_scan_state_1 in PreH26.
    destruct PreH26 as [_ [Hrows [_ [_ _]]]].
    unfold paren_output_rows_1.
    unfold string_length in Hi.
    rewrite <- Hi.
    rewrite <- Hrows.
    reflexivity.
  }
  assert (Hlevel : level = 0).
  {
    unfold paren_scan_state_1 in PreH26.
    destruct PreH26 as [_ [_ [Hlevel [_ _]]]].
    unfold paren_safe_input_1 in PreH23.
    destruct PreH23 as [_ [Hsafe_level _]].
    rewrite Hlevel.
    rewrite Hi.
    exact Hsafe_level.
  }
  assert (Hstart : start = -1).
  {
    unfold paren_scan_state_1 in PreH26.
    destruct PreH26 as [_ [_ [_ [Hstart [_ _]]]]].
    unfold paren_safe_input_1 in PreH23.
    destruct PreH23 as [_ [_ [Hsafe_start _]]].
    rewrite Hstart.
    rewrite Hi.
    exact Hsafe_start.
  }
  assert (Hspec : problem_1_spec_z str_l (paren_output_rows_1 str_l)).
  {
    unfold paren_safe_input_1 in PreH23.
    tauto.
  }
  Exists output_ptrs_2.
  split_pure_spatial.
  - rewrite Hrows.
    cancel.
  - rewrite Hrows in *.
    split_pures; dump_pre_spatial; try lia; auto.
Qed.
