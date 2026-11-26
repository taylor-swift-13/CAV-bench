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
From SimpleC.EE.CAV.proof_20260706_0316318082_p105_by_length Require Import p105_by_length_goal.
From SimpleC.EE.CAV.proof_20260706_0316318082_p105_by_length Require Import p105_by_length_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p105_by_length.
Local Open Scope sac.

Lemma proof_of_by_length_entail_wit_1_split_goal_1 : by_length_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_2 : by_length_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_3 : by_length_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_4 : by_length_entail_wit_1_split_goal_4.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_5 : by_length_entail_wit_1_split_goal_5.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_6 : by_length_entail_wit_1_split_goal_6.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_7 : by_length_entail_wit_1_split_goal_7.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_8 : by_length_entail_wit_1_split_goal_8.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_9 : by_length_entail_wit_1_split_goal_9.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_10 : by_length_entail_wit_1_split_goal_10.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_spatial : by_length_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1 : by_length_entail_wit_1.
Proof.
  pre_process_default; entailer!;
    try solve [ apply digit_payloads_string_safe_105_proof
              | unfold digit_ptr_105, digit_literal_105,
                  one_literal_105, two_literal_105, three_literal_105,
                  four_literal_105, five_literal_105, six_literal_105,
                  seven_literal_105, eight_literal_105, nine_literal_105;
                simpl; lia ].
  unfold digit_literals_heap_105, all_digit_literals_105, one_literal_105.
  sep_apply_l_atomic (nine_lit_to_store_105 LitMap).
  sep_apply_l_atomic (eight_lit_to_store_105 LitMap).
  sep_apply_l_atomic (seven_lit_to_store_105 LitMap).
  sep_apply_l_atomic (six_lit_to_store_105 LitMap).
  sep_apply_l_atomic (five_lit_to_store_105 LitMap).
  sep_apply_l_atomic (four_lit_to_store_105 LitMap).
  sep_apply_l_atomic (three_lit_to_store_105 LitMap).
  sep_apply_l_atomic (two_lit_to_store_105 LitMap).
  sep_apply_l_atomic (one_lit_to_store_105 LitMap).
  cancel.
Qed.

Lemma proof_of_by_length_entail_wit_2_split_goal_1 : by_length_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2_split_goal_2 : by_length_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2_split_goal_spatial : by_length_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2 : by_length_entail_wit_2.
Proof.
  pre_process_default.
  Exists (@nil Z).
  rewrite (IntArray.seg_empty retval_3 0 0).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 arr_size_pre).
  entailer!.
Qed. 

Lemma proof_of_by_length_entail_wit_3_split_goal_1 : by_length_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3_split_goal_2 : by_length_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3_split_goal_spatial : by_length_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3 : by_length_entail_wit_3.
Proof.
  pre_process_default.
  Exists (tmp_l_2 ++ (cons (Znth i input_l 0) nil)).
  entailer!.
  - rewrite PreH24.
    symmetry.
    apply copy_prefix_105_snoc.
    lia.
  - rewrite Zlength_app, PreH23.
    rewrite Zlength_cons, Zlength_nil.
    lia.
Qed. 

Lemma proof_of_by_length_entail_wit_4_split_goal_spatial : by_length_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_4 : by_length_entail_wit_4.
Proof.
  pre_process_default.
  assert (Hi : i = arr_size_pre) by lia.
  assert (Ht : tmp_l = input_l).
  { rewrite PreH24.
    unfold copy_prefix_105.
    rewrite Hi, PreH18.
    rewrite sublist_self by lia.
    reflexivity. }
  subst i tmp_l.
  rewrite Hi.
  rewrite IntArray.undef_seg_empty.
  entailer!.
Qed. 

Lemma proof_of_by_length_entail_wit_5_split_goal_1 : by_length_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_2 : by_length_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_3 : by_length_entail_wit_5_split_goal_3.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_spatial : by_length_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5 : by_length_entail_wit_5.
Proof.
  pre_process_default.
  assert (Hs : sorted_full_l = sorted_l_2).
  { rewrite <- PreH7.
    rewrite PreH2.
    rewrite sublist_self by lia.
    reflexivity. }
  subst sorted_full_l.
  Exists sorted_l_2.
  entailer!.
  destruct PreH27 as [_ Hrange].
  eapply int_range_list_105_perm; eauto.
Qed. 

Lemma proof_of_by_length_entail_wit_6 : by_length_entail_wit_6.
Proof.
  pre_process_default.
  subst out_size.
  Exists (@nil (list Z)) (@nil Z) sorted_l_2.
  rewrite (PtrArray.seg_empty data 0 0).
  sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg data arr_size_pre).
  entailer!.
  - unfold digit_ptrs_between_105.
    rewrite PreH18.
    replace (Zlength sorted_l_2 - 0) with (Zlength sorted_l_2) by lia.
    rewrite Zsublist_nil by lia.
    simpl.
    reflexivity.
  - unfold output_state_105, digit_words_between_105, digit_ptrs_between_105.
    replace (Zlength sorted_l_2 - 0) with (Zlength sorted_l_2) by lia.
    rewrite Zsublist_nil by lia.
    simpl.
    repeat split; lia.
Qed.

Lemma proof_of_by_length_entail_wit_7 : by_length_entail_wit_7.
Proof.
  pre_process_default.
  Exists output_rows_2 output_ptrs_2 sorted_l_2.
  assert (Hzrange :
    INT_MIN <= Znth (arr_size_pre - 1 - k) sorted_l_2 0 <= INT_MAX).
  { apply int_range_list_105_Znth; [exact PreH22 | rewrite <- PreH18; lia]. }
  sep_apply_l_atomic (IntArray.full_split_to_missing_i
    tmp ((arr_size_pre - 1) - k) arr_size_pre sorted_l_2 0).
  entailer!.
  cancel.
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_8 : by_length_entail_wit_8.
Proof.
  pre_process_default.
  Exists output_rows_2 output_ptrs_2 sorted_l.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    tmp i arr_size_pre (Znth i sorted_l 0) sorted_l).
  - dump_pre_spatial.
    lia.
  - rewrite replace_Znth_Znth by lia.
    entailer!.
    all: rewrite PreH29; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_1 : by_length_entail_wit_9_1.
Proof.
  pre_process_default.
  Exists output_rows_2 output_ptrs_2 sorted_l_2.
  assert (Hnext : output_state_105 LitMap sorted_l_2 (k + 1) output_rows_2 output_ptrs_2).
  { eapply output_state_105_skip_step
      with (d := Znth (arr_size_pre - 1 - k) sorted_l_2 0).
    - rewrite <- PreH19; lia.
    - replace (Zlength sorted_l_2 - 1 - k) with (arr_size_pre - 1 - k) by lia.
      reflexivity.
    - replace (Zlength sorted_l_2 - 1 - k) with (arr_size_pre - 1 - k) by lia.
      apply target_digit_105_false_high.
      rewrite <- PreH29, <- PreH38.
      exact PreH1.
    - exact PreH32. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [_ Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH19.
    exact Hptrs_next. }
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_2 : by_length_entail_wit_9_2.
Proof.
  pre_process_default.
  Exists output_rows_2 output_ptrs_2 sorted_l_2.
  assert (Hnext : output_state_105 LitMap sorted_l_2 (k + 1) output_rows_2 output_ptrs_2).
  { eapply output_state_105_skip_step
      with (d := Znth (arr_size_pre - 1 - k) sorted_l_2 0).
    - rewrite <- PreH18; lia.
    - replace (Zlength sorted_l_2 - 1 - k) with (arr_size_pre - 1 - k) by lia.
      reflexivity.
    - replace (Zlength sorted_l_2 - 1 - k) with (arr_size_pre - 1 - k) by lia.
      apply target_digit_105_false_low.
      rewrite <- PreH28, <- PreH37.
      exact PreH1.
    - exact PreH31. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [_ Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH18.
    exact Hptrs_next. }
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_3 : by_length_entail_wit_9_3.
Proof.
  left.
  pre_process_default.
  assert (Hd : d = 9) by lia.
  Exists (output_rows_2 ++ digit_payload_105 9 :: nil) (output_ptrs_2 ++ nine :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 9 :: nil) (output_ptrs_2 ++ nine :: nil)).
  { rewrite PreH19.
    eapply output_state_105_hit_step with (d := 9).
    - rewrite <- PreH27; lia.
    - rewrite <- PreH27.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH46.
      lia.
    - apply target_digit_105_true; lia.
    - exact PreH40. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ nine :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH27.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial.
    lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: nine)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_4 : by_length_entail_wit_9_4.
Proof.
  left; pre_process_default.
  assert (Hd : d = 8) by lia.
  Exists (output_rows_2 ++ digit_payload_105 8 :: nil) (output_ptrs_2 ++ eight :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 8 :: nil) (output_ptrs_2 ++ eight :: nil)).
  { rewrite PreH18.
    eapply output_state_105_hit_step with (d := 8).
    - rewrite <- PreH27; lia.
    - rewrite <- PreH27.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH46; lia.
    - apply target_digit_105_true; lia.
    - exact PreH40. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ eight :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH27.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial; lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: eight)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_5 : by_length_entail_wit_9_5.
Proof.
  left; pre_process_default.
  assert (Hd : d = 7) by lia.
  Exists (output_rows_2 ++ digit_payload_105 7 :: nil) (output_ptrs_2 ++ seven :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 7 :: nil) (output_ptrs_2 ++ seven :: nil)).
  { rewrite PreH16.
    eapply output_state_105_hit_step with (d := 7).
    - rewrite <- PreH26; lia.
    - rewrite <- PreH26.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH45; lia.
    - apply target_digit_105_true; lia.
    - exact PreH39. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ seven :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH26.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial; lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: seven)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_6 : by_length_entail_wit_9_6.
Proof.
  left; pre_process_default.
  assert (Hd : d = 6) by lia.
  Exists (output_rows_2 ++ digit_payload_105 6 :: nil) (output_ptrs_2 ++ six :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 6 :: nil) (output_ptrs_2 ++ six :: nil)).
  { rewrite PreH14.
    eapply output_state_105_hit_step with (d := 6).
    - rewrite <- PreH25; lia.
    - rewrite <- PreH25.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH44; lia.
    - apply target_digit_105_true; lia.
    - exact PreH38. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ six :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH25.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial; lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: six)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_7 : by_length_entail_wit_9_7.
Proof.
  left; pre_process_default.
  assert (Hd : d = 5) by lia.
  Exists (output_rows_2 ++ digit_payload_105 5 :: nil) (output_ptrs_2 ++ five :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 5 :: nil) (output_ptrs_2 ++ five :: nil)).
  { rewrite PreH12.
    eapply output_state_105_hit_step with (d := 5).
    - rewrite <- PreH24; lia.
    - rewrite <- PreH24.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH43; lia.
    - apply target_digit_105_true; lia.
    - exact PreH37. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ five :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH24.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial; lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: five)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_8 : by_length_entail_wit_9_8.
Proof.
  left; pre_process_default.
  assert (Hd : d = 4) by lia.
  Exists (output_rows_2 ++ digit_payload_105 4 :: nil) (output_ptrs_2 ++ four :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 4 :: nil) (output_ptrs_2 ++ four :: nil)).
  { rewrite PreH10.
    eapply output_state_105_hit_step with (d := 4).
    - rewrite <- PreH23; lia.
    - rewrite <- PreH23.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH42; lia.
    - apply target_digit_105_true; lia.
    - exact PreH36. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ four :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH23.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial; lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: four)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_9 : by_length_entail_wit_9_9.
Proof.
  left; pre_process_default.
  assert (Hd : d = 3) by lia.
  Exists (output_rows_2 ++ digit_payload_105 3 :: nil) (output_ptrs_2 ++ three :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 3 :: nil) (output_ptrs_2 ++ three :: nil)).
  { rewrite PreH8.
    eapply output_state_105_hit_step with (d := 3).
    - rewrite <- PreH22; lia.
    - rewrite <- PreH22.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH41; lia.
    - apply target_digit_105_true; lia.
    - exact PreH35. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ three :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH22.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial; lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: three)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_10 : by_length_entail_wit_9_10.
Proof.
  left; pre_process_default.
  assert (Hd : d = 2) by lia.
  Exists (output_rows_2 ++ digit_payload_105 2 :: nil) (output_ptrs_2 ++ two :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 2 :: nil) (output_ptrs_2 ++ two :: nil)).
  { rewrite PreH6.
    eapply output_state_105_hit_step with (d := 2).
    - rewrite <- PreH21; lia.
    - rewrite <- PreH21.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH40; lia.
    - apply target_digit_105_true; lia.
    - exact PreH34. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ two :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH21.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial; lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: two)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_9_11 : by_length_entail_wit_9_11.
Proof.
  left; pre_process_default.
  assert (Hd : d = 1) by lia.
  Exists (output_rows_2 ++ digit_payload_105 1 :: nil) (output_ptrs_2 ++ one :: nil) sorted_l_2.
  assert (Hnext :
    output_state_105 LitMap sorted_l_2 (k + 1)
      (output_rows_2 ++ digit_payload_105 1 :: nil) (output_ptrs_2 ++ one :: nil)).
  { rewrite PreH4.
    eapply output_state_105_hit_step with (d := 1).
    - rewrite <- PreH20; lia.
    - rewrite <- PreH20.
      replace (arr_size_pre - 1 - k) with i by lia.
      rewrite <- PreH39; lia.
    - apply target_digit_105_true; lia.
    - exact PreH33. }
  pose proof Hnext as Hnext_keep.
  destruct Hnext as [_ [Hrows_next Hptrs_next]].
  assert (Hptrs_goal :
    output_ptrs_2 ++ one :: nil =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  { rewrite PreH20.
    exact Hptrs_next. }
  replace out_size with (Zlength output_ptrs_2) by lia.
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head
    data (Zlength output_ptrs_2) arr_size_pre).
  - dump_pre_spatial; lia.
  - entailer!.
    + replace (Zlength (output_ptrs_2 +:: one)) with (Zlength output_ptrs_2 + 1).
      * cancel.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_by_length_entail_wit_10 : by_length_entail_wit_10.
Proof.
  left.
  pre_process_default.
  Exists output_rows_2 output_ptrs_2 sorted_l_2.
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_11 : by_length_entail_wit_11.
Proof.
  left.
  pre_process_default.
  assert (Hk : k = arr_size_pre) by lia.
  subst k.
  assert (Hspec_rel :
    problem_105_spec_z_of_output_state input_l sorted_l_2 output_rows_2 LitMap output_ptrs_2).
  { unfold problem_105_spec_z_of_output_state.
    intros Hsorted Hperm Hrows Hptrs.
    eapply problem_105_spec_z_of_output_state_intro; eauto. }
  Exists output_rows_2 output_ptrs_2 sorted_l_2.
  entailer!.
Qed.

Lemma proof_of_by_length_return_wit_1 : by_length_return_wit_1.
Proof.
  left.
  pre_process_default.
  destruct PreH21 as [_ [Hrows Hptrs]].
  assert (Hrows0 :
    output_rows_2 = digit_words_between_105 sorted_l 0 (Zlength sorted_l)).
  { rewrite Hrows.
    replace (Zlength sorted_l - arr_size_pre) with 0 by lia.
    reflexivity. }
  assert (Hptrs0 :
    output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l 0 (Zlength sorted_l)).
  { rewrite Hptrs.
    replace (Zlength sorted_l - arr_size_pre) with 0 by lia.
    reflexivity. }
  pose proof (PreH22 PreH18 PreH19 Hrows0 Hptrs0) as Hspec.
  Exists output_ptrs_2 output_rows_2 out_size data_2.
  entailer!.
  rewrite PreH24.
  cancel.
Qed.
