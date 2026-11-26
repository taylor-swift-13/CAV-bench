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
From SimpleC.EE.CAV.verify_20260711_2325584472_p105_by_length Require Import p105_by_length_goal.
From SimpleC.EE.CAV.verify_20260711_2325584472_p105_by_length Require Import p105_by_length_proof_auto.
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
  pre_process.
  sep_apply_l_atomic (one_lit_to_store_105 LitMap).
  sep_apply_l_atomic (two_lit_to_store_105 LitMap).
  sep_apply_l_atomic (three_lit_to_store_105 LitMap).
  sep_apply_l_atomic (four_lit_to_store_105 LitMap).
  sep_apply_l_atomic (five_lit_to_store_105 LitMap).
  sep_apply_l_atomic (six_lit_to_store_105 LitMap).
  sep_apply_l_atomic (seven_lit_to_store_105 LitMap).
  sep_apply_l_atomic (eight_lit_to_store_105 LitMap).
  sep_apply_l_atomic (nine_lit_to_store_105 LitMap).
  unfold digit_literals_heap_105, all_digit_literals_105, one_literal_105.
  entailer!;
    try apply digit_payloads_string_safe_105_proof;
    unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105,
      three_literal_105, four_literal_105, five_literal_105, six_literal_105,
      seven_literal_105, eight_literal_105, nine_literal_105; simpl; ring.
Qed.

Lemma proof_of_by_length_entail_wit_2_split_goal_1 : by_length_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2_split_goal_2 : by_length_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2_split_goal_spatial : by_length_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2 : by_length_entail_wit_2.
Proof. aggressive_pre_process. Qed.

Lemma proof_of_by_length_entail_wit_3_split_goal_1 : by_length_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3_split_goal_2 : by_length_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3_split_goal_spatial : by_length_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3 : by_length_entail_wit_3.
Proof.
  aggressive_pre_process.
  entailer!.
  - rewrite copy_prefix_105_snoc by lia. rewrite PreH24. reflexivity.
  - rewrite copy_prefix_105_Zlength by lia. reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_4_split_goal_spatial : by_length_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_4 : by_length_entail_wit_4.
Proof.
  aggressive_pre_process.
  assert (Hi: i = arr_size_pre) by lia.
  assert (Htmp: tmp_l = input_l).
  { rewrite PreH24. unfold copy_prefix_105. rewrite Hi. rewrite sublist_self by lia. reflexivity. }
  rewrite Hi. rewrite Htmp. entailer!.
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
  aggressive_pre_process.
  assert (Hfull: sorted_full_l = sorted_l_2).
  { rewrite <- PreH7. rewrite sublist_self by lia. reflexivity. }
  destruct PreH27 as [Hpre Hrange].
  rewrite Hfull.
  entailer!.
  apply int_range_list_105_perm with (a := input_l); [ unfold int_range_list_105; exact Hrange | exact PreH9 ].
Qed.

Lemma proof_of_by_length_entail_wit_6 : by_length_entail_wit_6.
Proof.
  aggressive_pre_process.
  pose proof (Zlength_nonneg sorted_l_2) as Hnn.
  assert (Hp: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - 0) arr_size_pre = nil).
  { unfold digit_ptrs_between_105. rewrite Zsublist_nil by lia. reflexivity. }
  Exists (@nil (list Z)).
  rewrite Hp.
  entailer!.
  - rewrite !Zlength_nil.
    sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg data arr_size_pre).
    rewrite (PtrArray.seg_empty data 0 0).
    entailer!.
  - unfold output_state_105.
    split; [ lia | split ].
    + unfold digit_words_between_105. rewrite Zsublist_nil by lia. reflexivity.
    + unfold digit_ptrs_between_105. rewrite Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_7 : by_length_entail_wit_7.
Proof.
  aggressive_pre_process.
  assert (Hidx: 0 <= arr_size_pre - 1 - k < Zlength sorted_l_2) by (rewrite <- PreH18; lia).
  pose proof (int_range_list_105_Znth sorted_l_2 (arr_size_pre - 1 - k) PreH22 Hidx) as Hbound.
  Exists output_rows_2 sorted_l_2.
  rewrite <- PreH31.
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_8 : by_length_entail_wit_8.
Proof.
  aggressive_pre_process.
  Exists output_rows_2 sorted_l.
  rewrite <- PreH39.
  entailer!.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full tmp i arr_size_pre (Znth i sorted_l 0) sorted_l).
  - entailer!.
  - rewrite replace_Znth_Znth. entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_1 : by_length_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  assert (HZ: arr_size_pre = Zlength sorted_l_2) by exact PreH19.
  assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre = output_ptrs_2).
  { rewrite PreH37. rewrite HZ.
    apply (digit_ptrs_between_105_skip_step LitMap sorted_l_2 k d).
    - lia.
    - rewrite PreH38, PreH29, HZ. reflexivity.
    - apply target_digit_105_false_high. lia. }
  Exists output_rows_2.
  rewrite Hpeq.
  entailer!.
  apply (output_state_105_skip_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2).
  - lia.
  - rewrite PreH38, PreH29, HZ. reflexivity.
  - apply target_digit_105_false_high. lia.
  - exact PreH32.
Qed.

Lemma proof_of_by_length_entail_wit_9_2 : by_length_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  assert (HZ: arr_size_pre = Zlength sorted_l_2) by exact PreH18.
  assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre = output_ptrs_2).
  { rewrite PreH36. rewrite HZ.
    apply (digit_ptrs_between_105_skip_step LitMap sorted_l_2 k d).
    - lia.
    - rewrite PreH37, PreH28, HZ. reflexivity.
    - apply target_digit_105_false_low. lia. }
  Exists output_rows_2.
  rewrite Hpeq.
  entailer!.
  apply (output_state_105_skip_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2).
  - lia.
  - rewrite PreH37, PreH28, HZ. reflexivity.
  - apply target_digit_105_false_low. lia.
  - exact PreH31.
Qed.

Lemma proof_of_by_length_entail_wit_9_3 : by_length_entail_wit_9_3.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_9_4 : by_length_entail_wit_9_4.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_9_5 : by_length_entail_wit_9_5.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_9_6 : by_length_entail_wit_9_6.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_9_7 : by_length_entail_wit_9_7.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_9_8 : by_length_entail_wit_9_8.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_9_9 : by_length_entail_wit_9_9.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_9_10 : by_length_entail_wit_9_10.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_9_11 : by_length_entail_wit_9_11.
Proof.
  aggressive_pre_process.
  match goal with H: arr_size_pre = Zlength sorted_l_2 |- _ => pose proof H as HZ end.
  match goal with
    Hdz: d = Znth i sorted_l_2 0, Hi: i = arr_size_pre - 1 - k |- _ =>
      assert (Hdeq: d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0)
        by (rewrite Hdz, Hi, HZ; reflexivity)
  end.
  assert (Htgt: target_digit_105 d = true) by (apply target_digit_105_true; lia).
  match goal with
    Hop: output_ptrs_2 = digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      assert (Hpeq: digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre
                  = output_ptrs_2 ++ (digit_ptr_105 LitMap d :: nil))
        by (rewrite Hop, HZ; apply (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d);
            [ lia | exact Hdeq | exact Htgt ])
  end.
  match goal with
  | |- context [ output_ptrs_2 +:: ?vv ] =>
      match goal with
        Hv: vv = digit_ptr_105 LitMap ?nn |- _ =>
          assert (Hone: vv = digit_ptr_105 LitMap d) by (replace d with nn by lia; exact Hv)
      end
  end.
  Exists (output_rows_2 ++ (digit_payload_105 d :: nil)).
  rewrite Hpeq, Hone.
  entailer!.
  - rewrite Zlength_app_cons.
    match goal with H: out_size = Zlength output_ptrs_2 |- _ => rewrite H end.
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data (Zlength output_ptrs_2) arr_size_pre); entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite Zlength_app_cons. lia.
  - match goal with Hos: output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      apply (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2);
      [ lia | exact Hdeq | exact Htgt | exact Hos ] end.
Qed.

Lemma proof_of_by_length_entail_wit_10 : by_length_entail_wit_10.
Proof.
  aggressive_pre_process.
  Exists output_rows_2.
  rewrite <- PreH30.
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_11 : by_length_entail_wit_11.
Proof.
  aggressive_pre_process.
  assert (Hk: k = arr_size_pre) by lia.
  Exists output_rows_2 output_ptrs_2.
  rewrite Hk in PreH26.
  entailer!.
  exact (problem_105_spec_z_of_output_state_intro input_l sorted_l_2 output_rows_2 LitMap output_ptrs_2).
Qed.

Lemma proof_of_by_length_return_wit_1 : by_length_return_wit_1.
Proof.
  aggressive_pre_process.
  unfold output_state_105 in PreH21.
  destruct PreH21 as [Hb [Hrows Hptrs]].
  assert (Hz0: Zlength sorted_l - arr_size_pre = 0) by lia.
  rewrite Hz0 in Hrows, Hptrs.
  assert (Hspec: problem_105_spec_z input_l output_rows_2).
  { unfold problem_105_spec_z_of_output_state in PreH22.
    apply PreH22; [ exact PreH18 | exact PreH19 | exact Hrows | exact Hptrs ]. }
  assert (HL: Zlength output_rows_2 = Zlength output_ptrs_2) by lia.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  rewrite HL. entailer!.
Qed.

