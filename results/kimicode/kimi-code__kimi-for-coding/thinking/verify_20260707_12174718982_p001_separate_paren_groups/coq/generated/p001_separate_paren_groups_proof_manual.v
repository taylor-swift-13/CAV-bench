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
From SimpleC.EE.CAV.verify_20260707_12174718982_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.verify_20260707_12174718982_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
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
    as Hscan by apply paren_scan_state_1_initial.
  assert (0 <= string_length str_l) by apply string_length_nonneg.
  Exists (@nil Z) (@nil (list Z)).
  simpl.
  split_pure_spatial.
  - sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 (retval + 1)).
    replace (retval + 1) with (string_length str_l + 1) by lia.
    rewrite Zlength_nil.
    rewrite (PtrArray.seg_empty retval_3 0 0).
    entailer!.
  - split_pures; dump_pre_spatial.
    all: try (first [lia | auto 10 | tauto]).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  left.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH6; entailer!).
  all: try (apply (paren_scan_state_1_step_open_continue str_l i level start output_rows_2);
            auto; try (unfold string_length in PreH6; rewrite PreH6 in PreH3; lia)).
  all: try (unfold paren_scan_state_1 in PreH27; intuition lia).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  left.
  pre_process.
  subst out_size level.
  assert (start = -1)
    by (apply (paren_scan_state_1_level0_start str_l i start output_rows_2); auto).
  subst start.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH6; entailer!).
  all: try (apply (paren_scan_state_1_step_open_start str_l i output_rows_2);
            auto; try (unfold string_length in PreH6; rewrite PreH6 in PreH3; lia)).
  all: try (first [lia | auto 10 | tauto | intuition]).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  left.
  pre_process.
  subst out_size.
  assert (level = 1) by lia.
  assert (paren_scan_state_1 str_l i 1 start output_rows_2)
    by (apply (paren_scan_state_1_change_level str_l i level 1 start output_rows_2);
        auto).
  assert (0 <= start) by (unfold paren_scan_state_1 in H0; intuition lia).
  assert (i + 1 <= Zlength str_l)
    by (unfold string_length in PreH9; rewrite PreH9 in PreH6; lia).
  assert (Zlength (paren_payload_1 str_l start (i + 1)) = (i + 1) - start)
    by (apply Zlength_paren_payload_1; lia).
  replace ((i + 1) - start) with (i - start + 1) in H3 by lia.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH9; entailer!).
  assert (CharArray.undef_full retval (i - start + 1 + 1) |--
          CharArray.full retval 0 nil **
          CharArray.undef_seg retval 0 (i - start + 1 + 1)).
  { sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg retval 0 ((i - start) + 1 + 1));
      [split_pures; dump_pre_spatial; lia |].
    sep_apply (strncpy_undef_seg_empty_to_full_nil retval).
    entailer!. }
  sep_apply H4.
  replace (start + 0) with start by lia.
  rewrite (paren_payload_1_empty str_l start).
  entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  left.
  pre_process.
  subst out_size level ch.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH5; entailer!).
  all: try (unfold naive_C_Rules.c_string in *; entailer!).
  all: try (rewrite (paren_payload_1_step_offset_c_string str_l start k);
            [ | unfold string_length in *; lia | unfold string_length in *; lia | unfold string_length in *; lia ]).
  all: try (change (naive_C_Rules.c_string str_l) with (c_string str_l) in *; entailer!).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  left.
  pre_process.
  subst out_size level ch.
  assert (k = len) by lia.
  subst k.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH5; entailer!).
  all: try (replace (start + len) with (i + 1) by lia).
  all: try (rewrite paren_row_1_unfold).
  all: try entailer!.
  all: try (rewrite (CharArray.undef_seg_empty row (len + 1))).
  all: try entailer!.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  left.
  pre_process.
  subst level ch.
  assert (paren_scan_state_1 str_l (i + 1) 0 (-1)
            (output_rows_2 ++ (paren_row_1 str_l start (i + 1) :: nil)))
    as Hscan
    by (apply (paren_scan_state_1_step_close_finish str_l i start output_rows_2);
        auto; try (unfold string_length in *; lia)).
  assert (Zlength (paren_row_1 str_l start (i + 1)) = len + 1)
    as Hrowlen.
  { unfold paren_row_1, naive_C_Rules.c_string.
    rewrite Zlength_app, Zlength_cons.
    simpl.
    rewrite Zlength_paren_payload_1;
      [ | lia | unfold string_length in *; lia ].
    replace (i + 1 - start) with len by lia.
    lia. }
  Exists ((output_ptrs_2 ++ (row :: nil))%list)
         ((output_rows_2 ++ (paren_row_1 str_l start (i + 1) :: nil))%list).
  entailer!.
  all: try (rewrite PreH5; entailer!).
  all: try (replace (len + 1) with (Zlength (paren_row_1 str_l start (i + 1))) by lia;
            sep_apply_l_atomic
              (paren_rows_heap_1_app_single output_ptrs_2 output_rows_2 row
                 (paren_row_1 str_l start (i + 1)))).
  all: try entailer!.
  all: try (unfold store_string in *; entailer!).
  all: try (rewrite Zlength_app; rewrite Zlength_cons; simpl; lia).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof.
  left.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH7; entailer!).
  all: try (apply (paren_scan_state_1_step_close_continue str_l i level start output_rows_2);
            auto; try (unfold string_length in PreH7; rewrite PreH7 in PreH4; lia)).
  all: try (unfold paren_scan_state_1 in PreH28; intuition lia).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof.
  left.
  pre_process.
  assert (Znth i (c_string str_l) 0 = 32)
    by (apply (valid_paren_input_1_space str_l i);
        auto; try (unfold string_length in *; lia)).
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH6; entailer!).
  all: try (apply (paren_scan_state_1_step_space str_l i level start output_rows_2);
            auto; try (unfold string_length in PreH6; rewrite PreH6 in PreH3; lia)).
  all: try (unfold paren_scan_state_1 in PreH27; intuition lia).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof.
  left.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH3; entailer!).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof.
  left.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH3; entailer!).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof.
  left.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH3; entailer!).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof.
  left.
  pre_process.
  subst out_size.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH3; entailer!).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof.
  left.
  pre_process.
  subst out_size.
  assert (i = n) by lia.
  assert (level = 0)
    by (unfold paren_scan_state_1 in PreH25;
        destruct PreH25 as [_ [_ [Hlevel [_ [_ _]]]]];
        rewrite H in Hlevel; rewrite Hlevel; auto).
  assert (start = -1)
    by (unfold paren_scan_state_1 in PreH25;
        destruct PreH25 as [_ [_ [_ [Hstart [_ _]]]]];
        rewrite H in Hstart; rewrite Hstart;
        unfold paren_safe_input_1 in PreH22; destruct PreH22 as [_ [_ [Hfin _]]];
        auto).
  assert (output_rows_2 = paren_output_rows_1 str_l)
    by (unfold paren_scan_state_1 in PreH25;
        destruct PreH25 as [_ [Hrows _]];
        rewrite H in Hrows; auto).
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  all: try (rewrite PreH4; entailer!).
Qed.
