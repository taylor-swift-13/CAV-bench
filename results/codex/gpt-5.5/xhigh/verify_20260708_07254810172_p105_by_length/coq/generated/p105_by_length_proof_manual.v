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
From SimpleC.EE.CAV.verify_20260708_07254810172_p105_by_length Require Import p105_by_length_goal.
From SimpleC.EE.CAV.verify_20260708_07254810172_p105_by_length Require Import p105_by_length_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p105_by_length.
Local Open Scope sac.

Lemma proof_of_by_length_entail_wit_1 : by_length_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (nine_lit_to_store_105 LitMap).
  sep_apply_l_atomic (eight_lit_to_store_105 LitMap).
  sep_apply_l_atomic (seven_lit_to_store_105 LitMap).
  sep_apply_l_atomic (six_lit_to_store_105 LitMap).
  sep_apply_l_atomic (five_lit_to_store_105 LitMap).
  sep_apply_l_atomic (four_lit_to_store_105 LitMap).
  sep_apply_l_atomic (three_lit_to_store_105 LitMap).
  sep_apply_l_atomic (two_lit_to_store_105 LitMap).
  sep_apply_l_atomic (one_lit_to_store_105 LitMap).
  unfold digit_literals_heap_105.
  entailer!.
  - exact digit_payloads_string_safe_105_proof.
  - unfold digit_ptr_105, nine_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
  - unfold digit_ptr_105, eight_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
  - unfold digit_ptr_105, seven_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
  - unfold digit_ptr_105, six_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
  - unfold digit_ptr_105, five_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
  - unfold digit_ptr_105, four_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
  - unfold digit_ptr_105, three_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
  - unfold digit_ptr_105, two_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
  - unfold digit_ptr_105, one_literal_105; simpl; rewrite Z.add_0_r; reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_2 : by_length_entail_wit_2.
Proof. aggressive_pre_process. Qed.

Lemma proof_of_by_length_entail_wit_3 : by_length_entail_wit_3.
Proof.
  aggressive_pre_process.
  entailer!.
  - rewrite (copy_prefix_105_snoc input_l i) by lia.
    rewrite <- PreH24.
    reflexivity.
  - rewrite copy_prefix_105_Zlength by lia.
    reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_4 : by_length_entail_wit_4.
Proof.
  aggressive_pre_process.
  assert (Htmp_len : Zlength tmp_l = arr_size_pre) by lia.
  rewrite Htmp_len in *.
  rewrite PreH23 in *.
  unfold copy_prefix_105 in PreH24.
  rewrite (sublist_self input_l arr_size_pre) in PreH24 by exact PreH18.
  subst tmp_l.
  cancel.
Qed.

Lemma proof_of_by_length_entail_wit_5 : by_length_entail_wit_5.
Proof.
  aggressive_pre_process.
  rewrite (sublist_self sorted_full_l arr_size_pre) in PreH7 by exact PreH2.
  subst sorted_l_2.
  unfold problem_105_pre_z in PreH27.
  destruct PreH27 as [_ Hrange].
  entailer!.
  eapply int_range_list_105_perm.
  - exact Hrange.
  - exact PreH9.
Qed.

Lemma proof_of_by_length_entail_wit_6 : by_length_entail_wit_6.
Proof.
  aggressive_pre_process.
  assert (Hptrs :
            digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - 0) arr_size_pre = nil).
  {
    unfold digit_ptrs_between_105.
    rewrite Z.sub_0_r, PreH18.
    rewrite Zsublist_nil by lia.
    reflexivity.
  }
  assert (Hrows :
            digit_words_between_105 sorted_l_2 (arr_size_pre - 0) arr_size_pre = nil).
  {
    unfold digit_words_between_105.
    rewrite Z.sub_0_r, PreH18.
    rewrite Zsublist_nil by lia.
    reflexivity.
  }
  rewrite Hptrs.
  Exists (@nil (list Z)).
  sep_apply_l_atomic (PtrArray.undef_full_split_to_undef_seg data 0 arr_size_pre);
    [ entailer! | ].
  simpl.
  rewrite (PtrArray.seg_empty data 0 0).
  rewrite (PtrArray.undef_seg_empty data 0).
  entailer!.
  unfold output_state_105.
  rewrite <- PreH18.
  rewrite Hrows, Hptrs.
  repeat split; simpl; lia || reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_7 : by_length_entail_wit_7.
Proof.
  aggressive_pre_process.
  Exists output_rows_2.
  Exists sorted_l_2.
  rewrite <- PreH31.
  entailer!.
  all:
    pose proof (int_range_list_105_Znth sorted_l_2 (arr_size_pre - 1 - k) PreH22 ltac:(lia));
    lia.
Qed.

Lemma proof_of_by_length_entail_wit_8 : by_length_entail_wit_8.
Proof.
  aggressive_pre_process.
  Exists output_rows_2.
  Exists sorted_l.
  rewrite <- PreH39.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full tmp i arr_size_pre (Znth i sorted_l 0) sorted_l);
    [ entailer! | ].
  rewrite replace_Znth_Znth.
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_1 : by_length_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    rewrite PreH38, PreH29, <- PreH19.
    reflexivity.
  }
  assert (Hfalse : target_digit_105 d = false)
    by (apply target_digit_105_false_high; lia).
  pose proof (output_state_105_skip_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                Hrange Hidx Hfalse PreH32) as Hstate.
  pose proof (digit_ptrs_between_105_skip_step LitMap sorted_l_2 k d
                Hrange Hidx Hfalse) as Hptr_step.
  rewrite <- PreH19 in Hptr_step.
  rewrite Hptr_step.
  Exists output_rows_2.
  rewrite <- PreH37.
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_2 : by_length_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    rewrite PreH37, PreH28, <- PreH18.
    reflexivity.
  }
  assert (Hfalse : target_digit_105 d = false)
    by (apply target_digit_105_false_low; lia).
  pose proof (output_state_105_skip_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                Hrange Hidx Hfalse PreH31) as Hstate.
  pose proof (digit_ptrs_between_105_skip_step LitMap sorted_l_2 k d
                Hrange Hidx Hfalse) as Hptr_step.
  rewrite <- PreH18 in Hptr_step.
  rewrite Hptr_step.
  Exists output_rows_2.
  rewrite <- PreH36.
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_3 : by_length_entail_wit_9_3.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    rewrite PreH46, PreH37, <- PreH27.
    reflexivity.
  }
  assert (Hd : d = 9) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                Hrange Hidx Htrue PreH40) as Hstate.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  rewrite <- PreH27 in Hptr_step.
  rewrite Hptr_step.
  rewrite <- PreH45.
  rewrite Hd.
  rewrite <- PreH19.
  rewrite <- PreH42.
  Exists (output_rows_2 +:: digit_payload_105 9).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  rewrite <- PreH42.
  rewrite <- PreH41.
  entailer!.
  rewrite Hd in Hstate.
  rewrite <- PreH19 in Hstate.
  exact Hstate.
Qed.

Lemma proof_of_by_length_entail_wit_9_4 : by_length_entail_wit_9_4.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    rewrite PreH46, PreH37, <- PreH27.
    reflexivity.
  }
  assert (Hd : d = 8) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                Hrange Hidx Htrue PreH40) as Hstate.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  rewrite <- PreH27 in Hptr_step.
  rewrite Hptr_step.
  rewrite <- PreH45.
  rewrite Hd.
  rewrite <- PreH18.
  rewrite <- PreH42.
  Exists (output_rows_2 +:: digit_payload_105 8).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  rewrite <- PreH42.
  rewrite <- PreH41.
  entailer!.
  rewrite Hd in Hstate.
  rewrite <- PreH18 in Hstate.
  exact Hstate.
Qed.

Lemma proof_of_by_length_entail_wit_9_5 : by_length_entail_wit_9_5.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    match goal with
    | Hval : d = Znth i sorted_l_2 0,
      Hi : i = arr_size_pre - 1 - k,
      Hlen : arr_size_pre = Zlength sorted_l_2 |- _ =>
        rewrite Hval, Hi, <- Hlen; reflexivity
    end.
  }
  assert (Hd : d = 7) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  match goal with
  | H : output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                    Hrange Hidx Htrue H) as Hstate
  end.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  match goal with
  | Hlen : arr_size_pre = Zlength sorted_l_2 |- _ => rewrite <- Hlen in Hptr_step
  end.
  rewrite Hptr_step.
  match goal with
  | Hptrs : output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      rewrite <- Hptrs
  end.
  rewrite Hd.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 7 |- _ => rewrite <- Halias
  end.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  Exists (output_rows_2 +:: digit_payload_105 7).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  match goal with
  | Hlenr : out_size = Zlength output_rows_2 |- _ => rewrite <- Hlenr
  end.
  entailer!.
  rewrite Hd in Hstate.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 7 |- _ => rewrite <- Halias in Hstate
  end.
  exact Hstate.
Qed.

Lemma proof_of_by_length_entail_wit_9_6 : by_length_entail_wit_9_6.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    match goal with
    | Hval : d = Znth i sorted_l_2 0,
      Hi : i = arr_size_pre - 1 - k,
      Hlen : arr_size_pre = Zlength sorted_l_2 |- _ =>
        rewrite Hval, Hi, <- Hlen; reflexivity
    end.
  }
  assert (Hd : d = 6) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  match goal with
  | H : output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                    Hrange Hidx Htrue H) as Hstate
  end.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  match goal with
  | Hlen : arr_size_pre = Zlength sorted_l_2 |- _ => rewrite <- Hlen in Hptr_step
  end.
  rewrite Hptr_step.
  match goal with
  | Hptrs : output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      rewrite <- Hptrs
  end.
  rewrite Hd.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 6 |- _ => rewrite <- Halias
  end.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  Exists (output_rows_2 +:: digit_payload_105 6).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  match goal with
  | Hlenr : out_size = Zlength output_rows_2 |- _ => rewrite <- Hlenr
  end.
  entailer!.
  rewrite Hd in Hstate.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 6 |- _ => rewrite <- Halias in Hstate
  end.
  exact Hstate.
Qed.

Lemma proof_of_by_length_entail_wit_9_7 : by_length_entail_wit_9_7.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    match goal with
    | Hval : d = Znth i sorted_l_2 0,
      Hi : i = arr_size_pre - 1 - k,
      Hlen : arr_size_pre = Zlength sorted_l_2 |- _ =>
        rewrite Hval, Hi, <- Hlen; reflexivity
    end.
  }
  assert (Hd : d = 5) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  match goal with
  | H : output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                    Hrange Hidx Htrue H) as Hstate
  end.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  match goal with
  | Hlen : arr_size_pre = Zlength sorted_l_2 |- _ => rewrite <- Hlen in Hptr_step
  end.
  rewrite Hptr_step.
  match goal with
  | Hptrs : output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      rewrite <- Hptrs
  end.
  rewrite Hd.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 5 |- _ => rewrite <- Halias
  end.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  Exists (output_rows_2 +:: digit_payload_105 5).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  match goal with
  | Hlenr : out_size = Zlength output_rows_2 |- _ => rewrite <- Hlenr
  end.
  entailer!.
  rewrite Hd in Hstate.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 5 |- _ => rewrite <- Halias in Hstate
  end.
  exact Hstate.
Qed.

Lemma proof_of_by_length_entail_wit_9_8 : by_length_entail_wit_9_8.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    match goal with
    | Hval : d = Znth i sorted_l_2 0,
      Hi : i = arr_size_pre - 1 - k,
      Hlen : arr_size_pre = Zlength sorted_l_2 |- _ =>
        rewrite Hval, Hi, <- Hlen; reflexivity
    end.
  }
  assert (Hd : d = 4) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  match goal with
  | H : output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                    Hrange Hidx Htrue H) as Hstate
  end.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  match goal with
  | Hlen : arr_size_pre = Zlength sorted_l_2 |- _ => rewrite <- Hlen in Hptr_step
  end.
  rewrite Hptr_step.
  match goal with
  | Hptrs : output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      rewrite <- Hptrs
  end.
  rewrite Hd.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 4 |- _ => rewrite <- Halias
  end.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  Exists (output_rows_2 +:: digit_payload_105 4).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  match goal with
  | Hlenr : out_size = Zlength output_rows_2 |- _ => rewrite <- Hlenr
  end.
  entailer!.
  rewrite Hd in Hstate.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 4 |- _ => rewrite <- Halias in Hstate
  end.
  exact Hstate.
Qed.

Lemma proof_of_by_length_entail_wit_9_9 : by_length_entail_wit_9_9.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    match goal with
    | Hval : d = Znth i sorted_l_2 0,
      Hi : i = arr_size_pre - 1 - k,
      Hlen : arr_size_pre = Zlength sorted_l_2 |- _ =>
        rewrite Hval, Hi, <- Hlen; reflexivity
    end.
  }
  assert (Hd : d = 3) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  match goal with
  | H : output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                    Hrange Hidx Htrue H) as Hstate
  end.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  match goal with
  | Hlen : arr_size_pre = Zlength sorted_l_2 |- _ => rewrite <- Hlen in Hptr_step
  end.
  rewrite Hptr_step.
  match goal with
  | Hptrs : output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      rewrite <- Hptrs
  end.
  rewrite Hd.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 3 |- _ => rewrite <- Halias
  end.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  Exists (output_rows_2 +:: digit_payload_105 3).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  match goal with
  | Hlenr : out_size = Zlength output_rows_2 |- _ => rewrite <- Hlenr
  end.
  entailer!.
  rewrite Hd in Hstate.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 3 |- _ => rewrite <- Halias in Hstate
  end.
  exact Hstate.
Qed.

Lemma proof_of_by_length_entail_wit_9_10 : by_length_entail_wit_9_10.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    match goal with
    | Hval : d = Znth i sorted_l_2 0,
      Hi : i = arr_size_pre - 1 - k,
      Hlen : arr_size_pre = Zlength sorted_l_2 |- _ =>
        rewrite Hval, Hi, <- Hlen; reflexivity
    end.
  }
  assert (Hd : d = 2) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  match goal with
  | H : output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                    Hrange Hidx Htrue H) as Hstate
  end.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  match goal with
  | Hlen : arr_size_pre = Zlength sorted_l_2 |- _ => rewrite <- Hlen in Hptr_step
  end.
  rewrite Hptr_step.
  match goal with
  | Hptrs : output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      rewrite <- Hptrs
  end.
  rewrite Hd.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 2 |- _ => rewrite <- Halias
  end.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  Exists (output_rows_2 +:: digit_payload_105 2).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  match goal with
  | Hlenr : out_size = Zlength output_rows_2 |- _ => rewrite <- Hlenr
  end.
  entailer!.
  rewrite Hd in Hstate.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 2 |- _ => rewrite <- Halias in Hstate
  end.
  exact Hstate.
Qed.

Lemma proof_of_by_length_entail_wit_9_11 : by_length_entail_wit_9_11.
Proof.
  aggressive_pre_process.
  assert (Hrange : 0 <= k < Zlength sorted_l_2) by lia.
  assert (Hidx : d = Znth (Zlength sorted_l_2 - 1 - k) sorted_l_2 0).
  {
    match goal with
    | Hval : d = Znth i sorted_l_2 0,
      Hi : i = arr_size_pre - 1 - k,
      Hlen : arr_size_pre = Zlength sorted_l_2 |- _ =>
        rewrite Hval, Hi, <- Hlen; reflexivity
    end.
  }
  assert (Hd : d = 1) by lia.
  assert (Htrue : target_digit_105 d = true)
    by (apply target_digit_105_true; lia).
  match goal with
  | H : output_state_105 LitMap sorted_l_2 k output_rows_2 output_ptrs_2 |- _ =>
      pose proof (output_state_105_hit_step LitMap sorted_l_2 k d output_rows_2 output_ptrs_2
                    Hrange Hidx Htrue H) as Hstate
  end.
  pose proof (digit_ptrs_between_105_hit_step LitMap sorted_l_2 k d
                Hrange Hidx Htrue) as Hptr_step.
  match goal with
  | Hlen : arr_size_pre = Zlength sorted_l_2 |- _ => rewrite <- Hlen in Hptr_step
  end.
  rewrite Hptr_step.
  match goal with
  | Hptrs : output_ptrs_2 =
      digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre |- _ =>
      rewrite <- Hptrs
  end.
  rewrite Hd.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 1 |- _ => rewrite <- Halias
  end.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  Exists (output_rows_2 +:: digit_payload_105 1).
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data out_size arr_size_pre);
    [ entailer! | ].
  rewrite !Zlength_app_cons.
  match goal with
  | Hlenp : out_size = Zlength output_ptrs_2 |- _ => rewrite <- Hlenp
  end.
  match goal with
  | Hlenr : out_size = Zlength output_rows_2 |- _ => rewrite <- Hlenr
  end.
  entailer!.
  rewrite Hd in Hstate.
  match goal with
  | Halias : ?ptr = digit_ptr_105 LitMap 1 |- _ => rewrite <- Halias in Hstate
  end.
  exact Hstate.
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
  assert (Hk : k = arr_size_pre) by lia.
  subst k.
  Exists output_rows_2 output_ptrs_2.
  entailer!.
  unfold problem_105_spec_z_of_output_state.
  intros.
  eapply problem_105_spec_z_of_output_state_intro; eauto.
Qed.

Lemma proof_of_by_length_return_wit_1 : by_length_return_wit_1.
Proof.
  aggressive_pre_process.
  Exists output_ptrs_2 output_rows_2.
  entailer!.
  - rewrite <- PreH23.
    rewrite <- PreH24.
    cancel.
  - unfold problem_105_spec_z_of_output_state in PreH22.
    apply PreH22; try assumption.
    + destruct PreH21 as [_ [Hrows _]].
      replace (Zlength sorted_l - arr_size_pre) with 0 in Hrows by lia.
      exact Hrows.
    + destruct PreH21 as [_ [_ Hptrs]].
      replace (Zlength sorted_l - arr_size_pre) with 0 in Hptrs by lia.
      exact Hptrs.
Qed.
