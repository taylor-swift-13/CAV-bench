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
From SimpleC.EE.CAV.verify_20260706_00502218136_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.verify_20260706_00502218136_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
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
  subst retval.
  Exists (@nil Z) (@nil (list Z)).
  unfold store_string.
  sep_apply_l_atomic
    (PtrArray.undef_full_split_to_undef_seg retval_3 0 (string_length str_l + 1)).
  - dump_pre_spatial.
    lia.
  - rewrite (PtrArray.undef_seg_empty retval_3 0).
    rewrite (PtrArray.seg_empty retval_3 0 0).
    rewrite Zlength_nil.
    simpl paren_rows_heap_1.
    entailer!.
    + apply paren_scan_state_1_initial.
    + unfold string_length.
      pose proof (Zlength_nonneg str_l).
      lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  pre_process.
  subst n out_size.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  - apply paren_scan_state_1_step_open_continue; auto; lia.
  - apply paren_scan_state_1_nonzero_start
      with (s := str_l) (i := i) (level := level) (rows := output_rows_2); auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  pre_process.
  subst n out_size level.
  pose proof (paren_scan_state_1_level0_start _ _ _ _ PreH27) as Hstart.
  subst start.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  apply paren_scan_state_1_step_open_start; auto; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  pre_process.
  subst n out_size.
  assert (Hlevel : level = 1) by lia.
  subst level.
  pose proof (paren_scan_state_1_nonzero_start
                str_l i 1 start output_rows_2 PreH30 ltac:(lia)) as Hstart.
  Exists output_ptrs_2.
  Exists output_rows_2.
  replace (paren_payload_1 str_l start (start + 0)) with (@nil Z).
  2: { replace (start + 0) with start by lia; symmetry; apply paren_payload_1_empty. }
  unfold store_string.
  sep_apply_l_atomic
    (CharArray.undef_full_split_to_undef_seg retval 0 (i - start + 1 + 1)).
  - dump_pre_spatial.
    lia.
  - rewrite (CharArray.undef_seg_empty retval 0).
    rewrite (CharArray.full_empty retval 0).
    entailer!.
    + rewrite Zlength_paren_payload_1; unfold string_length in *; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  pre_process.
  subst n out_size.
  Exists output_ptrs_2.
  Exists output_rows_2.
  replace (app (paren_payload_1 str_l start (start + k))
             (Znth (start + k) (c_string str_l) 0 :: nil))
    with (paren_payload_1 str_l start (start + (k + 1))).
  2: { apply paren_payload_1_step_offset_c_string; unfold string_length in *; lia. }
  unfold store_string.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  pre_process.
  subst n out_size.
  assert (Hk : k = len) by lia.
  subst k.
  Exists output_ptrs_2.
  Exists output_rows_2.
  replace (start + len) with (i + 1) by lia.
  rewrite <- (paren_row_1_unfold str_l start (i + 1)).
  unfold store_string.
  rewrite (CharArray.undef_seg_empty row (len + 1)).
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  pre_process.
  subst n out_size level.
  Exists (app output_ptrs_2 (row :: nil)).
  Exists (app output_rows_2 (paren_row_1 str_l start (i + 1) :: nil)).
  unfold store_string.
  assert (Hrowlen :
            Zlength (paren_row_1 str_l start (i + 1)) = len + 1).
  {
    rewrite paren_row_1_unfold, Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Zlength_paren_payload_1; unfold string_length in *; lia.
  }
  rewrite <- Hrowlen.
  sep_apply_l_atomic
    (paren_rows_heap_1_app_single
       output_ptrs_2 output_rows_2 row (paren_row_1 str_l start (i + 1))).
  - dump_pre_spatial.
    lia.
  - entailer!.
    + eapply paren_scan_state_1_step_close_finish.
      * exact PreH25.
      * lia.
      * change (Znth i (c_string str_l) 0 = 41).
        rewrite <- PreH14; exact PreH13.
      * unfold string_length in *; lia.
    + change (output_ptrs_2 +:: row) with (app output_ptrs_2 (row :: nil)).
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + change (output_rows_2 +:: paren_row_1 str_l start (i + 1))
        with (app output_rows_2 (paren_row_1 str_l start (i + 1) :: nil)).
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof.
  pre_process.
  subst n out_size.
  assert (Hpos : 0 < level).
  {
    unfold paren_safe_input_1 in PreH25.
    destruct PreH25 as [Hsafe _].
    assert (Hi : 0 <= i < Zlength str_l) by (unfold string_length in *; lia).
    specialize (Hsafe i Hi PreH2).
    pose proof PreH28 as Hstate.
    unfold paren_scan_state_1 in Hstate.
    destruct Hstate as [_ [_ [Hlevel_eq _]]].
    rewrite <- Hlevel_eq in Hsafe.
    lia.
  }
  pose proof (paren_scan_state_1_nonzero_start
                str_l i level start output_rows_2 PreH28 ltac:(lia)) as Hstart.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  - apply paren_scan_state_1_step_close_continue; auto; lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof.
  pre_process.
  subst n out_size.
  assert (Hspace : Znth i (c_string str_l) 0 = 32).
  {
    assert (Hi : 0 <= i < Zlength str_l) by (unfold string_length in *; lia).
    apply valid_paren_input_1_space; auto.
  }
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
  apply paren_scan_state_1_step_space; auto.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof.
  pre_process.
  subst n out_size.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof.
  pre_process.
  subst n out_size.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof.
  pre_process.
  subst n out_size.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof.
  pre_process.
  subst n out_size.
  Exists output_ptrs_2.
  Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof.
  pre_process.
  subst n out_size.
  assert (Hi : i = string_length str_l) by lia.
  subst i.
  unfold paren_scan_state_1 in PreH25.
  destruct PreH25 as [_ [Hrows [Hlevel [Hstart _]]]].
  pose proof PreH22 as Hsafe_input.
  unfold paren_safe_input_1 in PreH22.
  destruct PreH22 as [_ [Hfinal_level [Hfinal_start Hspec]]].
  assert (Houtrows : output_rows_2 = paren_output_rows_1 str_l).
  {
    unfold paren_output_rows_1.
    unfold string_length in Hrows.
    exact Hrows.
  }
  assert (Hlevel0 : level = 0).
  {
    unfold string_length in Hlevel.
    rewrite Hfinal_level in Hlevel.
    exact Hlevel.
  }
  assert (Hstart_final : start = -1).
  {
    unfold string_length in Hstart.
    rewrite Hfinal_start in Hstart.
    exact Hstart.
  }
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  entailer!.
  - rewrite Houtrows.
    exact Hspec.
Qed.
