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
From SimpleC.EE.CAV.verify_20260706_09370624474_p001_separate_paren_groups Require Import p001_separate_paren_groups_goal.
From SimpleC.EE.CAV.verify_20260706_09370624474_p001_separate_paren_groups Require Import p001_separate_paren_groups_proof_auto.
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
  rewrite PreH3.
  split_pure_spatial.
  - unfold store_string.
    rewrite Zlength_nil.
    unfold paren_rows_heap_1.
    sep_apply (PtrArray.undef_full_to_undef_seg retval_3 (string_length str_l + 1)).
    rewrite PtrArray.seg_empty.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia;
      try (rewrite Zlength_nil; reflexivity);
      try (apply paren_scan_state_1_initial).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_1 : separate_paren_groups_entail_wit_2_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH11, <- PreH6.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia;
      try (apply (paren_scan_state_1_step_open_continue str_l i level start output_rows_2);
           [ assumption | assumption | assumption | lia ]);
      try (apply (paren_scan_state_1_nonzero_start str_l i level start output_rows_2);
           [ assumption | assumption ]).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_2_2 : separate_paren_groups_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH11, <- PreH6.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia;
      try (replace (level + 1) with 1 by lia;
           apply (paren_scan_state_1_step_open_start str_l i output_rows_2);
           [ pose proof (paren_scan_state_1_change_level str_l i level 0 start output_rows_2 PreH27 PreH1) as Hscan0;
             pose proof (paren_scan_state_1_level0_start str_l i start output_rows_2 Hscan0) as Hstart;
             rewrite Hstart in Hscan0; exact Hscan0
           | assumption
           | lia ]).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_3 : separate_paren_groups_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite Z.add_0_r.
    rewrite paren_payload_1_empty.
    rewrite CharArray.full_empty.
    rewrite <- PreH14, <- PreH9.
    sep_apply (CharArray.undef_full_split_to_undef_seg retval 0 (((i - start) + 1) + 1)).
    + rewrite CharArray.undef_seg_empty.
      cancel.
      split_pure_spatial; try (apply derivable1_refl); try reflexivity; try lia; try assumption.
    + lia.
  - assert (Hlev : level = 1) by lia.
    assert (Hne : level <> 0) by lia.
    pose proof (paren_scan_state_1_change_level str_l i level 1 start output_rows_2 PreH30 Hlev) as Hscan1.
    pose proof (paren_scan_state_1_nonzero_start str_l i level start output_rows_2 PreH30 Hne) as Hstart.
    split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia; try congruence;
      try (replace ((i - start) + 1) with ((i + 1) - start) by lia;
           apply Zlength_paren_payload_1; [ split; lia | lia ]).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_4 : separate_paren_groups_entail_wit_4.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    assert (Heq : paren_payload_1 str_l start (start + (k + 1)) =
                 paren_payload_1 str_l start (start + k) ++ [Znth (start + k) (c_string str_l) 0])
      by (apply paren_payload_1_step_offset_c_string; lia).
    rewrite Heq.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia; try congruence;
      try (apply (paren_scan_state_1_change_level str_l i 1 1 start output_rows_2);
           [ assumption | reflexivity ]);
      try (assert (HZ : Zlength (paren_payload_1 str_l start (i + 1)) = len)
           by (apply Zlength_paren_payload_1; [ split; lia | lia ]);
           assumption).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_5 : separate_paren_groups_entail_wit_5.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite CharArray.undef_seg_empty.
    assert (Hk : start + k = i + 1) by lia.
    rewrite Hk.
    rewrite paren_row_1_unfold.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia; try congruence;
      try (apply (paren_scan_state_1_change_level str_l i 1 1 start output_rows_2);
           [ assumption | reflexivity ]);
      try (assert (HZ : Zlength (paren_payload_1 str_l start (i + 1)) = len)
           by (apply Zlength_paren_payload_1; [ split; lia | lia ]);
           assumption).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_6 : separate_paren_groups_entail_wit_6.
Proof.
  pre_process.
  Exists (output_ptrs_2 ++ (row :: nil)) (output_rows_2 ++ (paren_row_1 str_l start (i + 1) :: nil)).
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH5, <- PreH11.
    rewrite <- PreH18.
    sep_apply (paren_rows_heap_1_app_single output_ptrs_2 output_rows_2 row (paren_row_1 str_l start (i + 1)));
    [ cancel; entailer! | assumption ].
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia; try congruence;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia);
      try (assert (Hlev : level = 0) by lia;
           rewrite Hlev;
           apply (paren_scan_state_1_step_close_finish str_l i start output_rows_2);
           [ assumption | lia | assumption | lia ]).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_7 : separate_paren_groups_entail_wit_7.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH12, <- PreH7.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia; try congruence;
      try (assert (Hne : level - 1 <> 0) by assumption;
           apply (paren_scan_state_1_step_close_continue str_l i level start output_rows_2);
           [ assumption | assumption | assumption | assumption | lia ]);
      try (apply (paren_scan_state_1_nonzero_start str_l i level start output_rows_2);
           [ assumption | lia ]).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_8 : separate_paren_groups_entail_wit_8.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH12, <- PreH7.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia; try congruence;
      try (apply (paren_scan_state_1_step_space str_l i level start output_rows_2);
           [ assumption | assumption | lia ]);
      try (apply (valid_paren_input_1_space str_l i);
           [ assumption | lia | assumption | assumption ]).
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_1 : separate_paren_groups_entail_wit_9_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH8, <- PreH3.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_2 : separate_paren_groups_entail_wit_9_2.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH9, <- PreH3.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_3 : separate_paren_groups_entail_wit_9_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH8, <- PreH3.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_9_4 : separate_paren_groups_entail_wit_9_4.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2.
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    rewrite <- PreH8, <- PreH3.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia.
Qed.

Lemma proof_of_separate_paren_groups_entail_wit_10 : separate_paren_groups_entail_wit_10.
Proof.
  pre_process.
  Exists output_ptrs_2 (paren_output_rows_1 str_l).
  unfold string_length in *.
  split_pure_spatial.
  - unfold store_string.
    assert (Hi : i = Zlength str_l) by lia.
    assert (Hrows : output_rows_2 = paren_output_rows_1 str_l).
    { unfold paren_output_rows_1, paren_completed_rows_1.
      unfold paren_scan_state_1 in PreH25.
      destruct PreH25 as [_ [Hrows _]].
      rewrite <- Hrows, <- Hi. reflexivity. }
    rewrite Hrows.
    rewrite <- PreH9.
    cancel.
    entailer!; try lia; try reflexivity; try assumption.
  - split_pures; dump_pre_spatial;
      try reflexivity; try assumption; try lia; try congruence;
      try (assert (Hi : i = Zlength str_l) by lia;
           unfold paren_scan_state_1 in PreH25;
           destruct PreH25 as [_ [_ [Hlev [_ [Hnonneg Hcases]]]]];
           unfold paren_safe_input_1 in PreH22;
           destruct PreH22 as [Hsafe [Hlev0 Hstart0]];
           assert (Hsi : paren_scan_level_1 str_l i = level) by lia;
           rewrite Hsi in Hlev0;
           rewrite <- Hi in Hlev0; assumption);
      try (assert (Hi : i = Zlength str_l) by lia;
           unfold paren_scan_state_1 in PreH25;
           destruct PreH25 as [_ [_ [_ [Hstart0 _]]]];
           unfold paren_safe_input_1 in PreH22;
           destruct PreH22 as [_ [_ [Hstart0 _]]];
           assert (Hsi : paren_scan_start_1 str_l i = start) by lia;
           rewrite Hsi in Hstart0;
           rewrite <- Hi in Hstart0; assumption);
      try (assert (Hi : i = Zlength str_l) by lia;
           unfold paren_scan_state_1 in PreH25;
           destruct PreH25 as [_ [Hrows _]];
           unfold paren_output_rows_1, paren_completed_rows_1;
           rewrite <- Hrows, <- Hi; reflexivity);
      try (apply (proj2 (proj2 (proj2 PreH22)))).
Qed.

