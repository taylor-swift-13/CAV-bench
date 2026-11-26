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
From SimpleC.EE.CAV.verify_20260712_01283911250_p112_reverse_delete Require Import p112_reverse_delete_goal.
From SimpleC.EE.CAV.verify_20260712_01283911250_p112_reverse_delete Require Import p112_reverse_delete_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p112_reverse_delete.
Local Open Scope sac.

(* ===== Safety obligations (integer bounds in the palindrome loop) ===== *)

Ltac reverse_delete_safety_bound :=
  pre_process;
  match goal with
  | H : filter_prefix_state_112 ?s ?c ?ii ?out, Hk : ?kk = Zlength ?out |- _ =>
      pose proof (filter_prefix_state_112_length_le s c ii out H) as Hlen;
      pose proof (Zlength_nonneg out) as Hnn;
      assert (Hk2 : kk ÷ 2 <= kk) by (apply (Z.quot_le_upper_bound kk 2 kk); lia)
  end;
  split_pures; dump_pre_spatial; lia.

Lemma proof_of_reverse_delete_safety_wit_20 : reverse_delete_safety_wit_20.
Proof. reverse_delete_safety_bound. Qed.

Lemma proof_of_reverse_delete_safety_wit_21 : reverse_delete_safety_wit_21.
Proof. reverse_delete_safety_bound. Qed.

Lemma proof_of_reverse_delete_safety_wit_22 : reverse_delete_safety_wit_22.
Proof. reverse_delete_safety_bound. Qed.

Lemma proof_of_reverse_delete_safety_wit_23 : reverse_delete_safety_wit_23.
Proof. reverse_delete_safety_bound. Qed.

Lemma proof_of_reverse_delete_safety_wit_28 : reverse_delete_safety_wit_28.
Proof. reverse_delete_safety_bound. Qed.

Lemma proof_of_reverse_delete_safety_wit_29 : reverse_delete_safety_wit_29.
Proof. reverse_delete_safety_bound. Qed.

(* ===== Entailment obligations ===== *)

(* Loop 1 (filter) initial invariant: filtered prefix is empty. *)
Lemma proof_of_reverse_delete_entail_wit_1 : reverse_delete_entail_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (string_length_nonneg s_l).
  split_pure_spatial.
  - cancel (CharArray.undef_full retval_2 (retval + 1)).
    cancel (PtrArray.undef_full retval_4 2).
  - split_pures; dump_pre_spatial;
      try apply filter_prefix_state_112_initial;
      try (rewrite Zlength_nil; reflexivity);
      try lia.
Qed.

(* Loop 1 body, character NOT in c: append it to the filtered prefix. *)
Lemma proof_of_reverse_delete_entail_wit_2 : reverse_delete_entail_wit_2.
Proof.
  aggressive_pre_process.
  assert (Hn : n = Zlength s_l) by (rewrite PreH8; unfold string_length; reflexivity).
  assert (Hib : 0 <= i < Zlength s_l) by lia.
  destruct PreH20 as [Hvs Hvc].
  pose proof (Hvs i Hib) as Hchar.
  assert (He : Znth i (c_string s_l) 0 = Znth i s_l 0)
    by (apply c_string_Znth_inside; unfold string_length; lia).
  assert (Hr : - 2 ^ (8 - 1) <= Znth i s_l 0 < 2 ^ (8 - 1))
    by (change (2 ^ (8 - 1)) with 128; lia).
  pose proof (signed_last_nbits_eq (Znth i s_l 0) 8 ltac:(lia) Hr) as Hsln.
  rewrite PreH1 in PreH2.
  assert (Hnotin : ~ char_in_z_112 (Znth i s_l 0) c_l).
  { apply (strchr_result_zero_not_in_112 c_l (Znth i s_l 0) c_pre).
    - rewrite <- He. exact PreH2.
    - lia. }
  assert (Hstep : filter_prefix_state_112 s_l c_l (i + 1)
                    (filtered_l_2 ++ Znth i s_l 0 :: nil))
    by (apply filter_prefix_state_112_step_add; try assumption; lia).
  split_pure_spatial.
  - cancel (PtrArray.undef_full data 2).
  - split_pures; dump_pre_spatial;
      try (rewrite He, Hsln; exact Hstep);
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia);
      try (rewrite He; lia);
      try assumption; try lia.
Qed.

(* Loop 1 body, character IN c: skip it (filtered prefix unchanged). *)
Lemma proof_of_reverse_delete_entail_wit_3 : reverse_delete_entail_wit_3.
Proof.
  aggressive_pre_process.
  assert (Hn : n = Zlength s_l) by (rewrite PreH8; unfold string_length; reflexivity).
  assert (Hib : 0 <= i < Zlength s_l) by lia.
  destruct PreH20 as [Hvs Hvc].
  pose proof (Hvs i Hib) as Hchar.
  assert (He : Znth i (c_string s_l) 0 = Znth i s_l 0)
    by (apply c_string_Znth_inside; unfold string_length; lia).
  assert (Hin : char_in_z_112 (Znth i s_l 0) c_l).
  { apply (strchr_result_nonzero_in_112 c_l (Znth i s_l 0) retval c_pre); try assumption.
    - rewrite <- He. exact PreH2.
    - lia. }
  assert (Hstep : filter_prefix_state_112 s_l c_l (i + 1) filtered_l_2)
    by (apply filter_prefix_state_112_step_skip; try assumption; lia).
  split_pure_spatial.
  - cancel (PtrArray.undef_full data 2).
  - split_pures; dump_pre_spatial;
      try exact Hstep; try (rewrite He; lia); try assumption; try lia.
Qed.

(* Loop 1 exit: append the terminating NUL, obtaining a full C string. *)
Lemma proof_of_reverse_delete_entail_wit_5 : reverse_delete_entail_wit_5.
Proof.
  aggressive_pre_process.
  assert (Hkz : k = Zlength filtered_l_2) by assumption.
  assert (Hksl : k = string_length filtered_l_2) by (rewrite Hkz; unfold string_length; reflexivity).
  Exists filtered_l_2.
  split_pure_spatial.
  - unfold c_string.
    replace (string_length filtered_l_2 + 1) with (k + 1) by lia.
    cancel (CharArray.full filtered (k + 1) (filtered_l_2 ++ 0 :: nil)).
    cancel (PtrArray.undef_full data 2).
  - split_pures; dump_pre_spatial; try assumption;
      try (replace n with i by lia; assumption); try lia.
Qed.

(* Loop 2 (palindrome) initial invariant: empty mirror prefix, pal = 1. *)
Lemma proof_of_reverse_delete_entail_wit_6 : reverse_delete_entail_wit_6.
Proof.
  pre_process.
  pose proof (Zlength_nonneg filtered_l_2).
  Left.
  Exists filtered_l_2.
  split_pure_spatial.
  - cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (store_string filtered filtered_l_2).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.undef_full data 2).
    entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + apply Z.quot_pos; lia.
    + rewrite PreH8. apply palindrome_scan_state_112_initial.
Qed.

(* Loop 2 body, matched mirror pair, pal was 1: keep pal = 1. *)
Lemma proof_of_reverse_delete_entail_wit_7_1 : reverse_delete_entail_wit_7_1.
Proof.
  pre_process.
  subst pal.
  pose proof (Zlength_nonneg filtered_l_2) as Hnn.
  assert (Hk2 : k ÷ 2 <= k) by (apply (Z.quot_le_upper_bound k 2 k); lia).
  assert (Hci : Znth i (c_string filtered_l_2) 0 = Znth i filtered_l_2 0)
    by (apply c_string_Znth_inside; unfold string_length; lia).
  assert (Hcj : Znth (k - 1 - i) (c_string filtered_l_2) 0 = Znth (k - 1 - i) filtered_l_2 0)
    by (apply c_string_Znth_inside; unfold string_length; lia).
  assert (Hmatch : Znth i filtered_l_2 0 = Znth (Zlength filtered_l_2 - 1 - i) filtered_l_2 0).
  { rewrite <- Hci.
    replace (Zlength filtered_l_2 - 1 - i) with (k - 1 - i) by lia.
    rewrite <- Hcj.
    exact PreH1. }
  Left.
  Exists filtered_l_2.
  split_pure_spatial.
  - cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (store_string filtered filtered_l_2).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.undef_full data 2).
    entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply palindrome_scan_state_112_step_match; try assumption.
    split; lia.
Qed.

(* Loop 2 body, matched mirror pair, pal was 0: keep pal = 0. *)
Lemma proof_of_reverse_delete_entail_wit_7_2 : reverse_delete_entail_wit_7_2.
Proof.
  pre_process.
  subst pal.
  pose proof (Zlength_nonneg filtered_l_2) as Hnn.
  assert (Hk2 : k ÷ 2 <= k) by (apply (Z.quot_le_upper_bound k 2 k); lia).
  Right.
  Exists filtered_l_2.
  split_pure_spatial.
  - cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (store_string filtered filtered_l_2).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.undef_full data 2).
    entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply palindrome_scan_state_112_step_false; try assumption.
    split; lia.
Qed.

(* After data[0] = filtered; break path with pal already 0. *)
Lemma proof_of_reverse_delete_entail_wit_8_1 : reverse_delete_entail_wit_8_1.
Proof.
  pre_process.
  subst pal.
  pose proof (Zlength_nonneg filtered_l_2) as Hnn.
  assert (Hk2 : k ÷ 2 <= k) by (apply (Z.quot_le_upper_bound k 2 k); lia).
  Left.
  Exists filtered_l_2.
  split_pure_spatial.
  - unfold store_string.
    sep_apply (PtrArray.seg_single data 0 filtered).
    sep_apply (PtrArray.undef_missing_i_to_undef_seg_head data 0 2 ltac:(lia)).
    replace (0 + 1) with 1 by lia.
    cancel (CharArray.full s_pre (string_length s_l + 1) (c_string s_l)).
    cancel (CharArray.full c_pre (string_length c_l + 1) (c_string c_l)).
    cancel (CharArray.full filtered (string_length filtered_l_2 + 1) (c_string filtered_l_2)).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.seg data 0 1 (filtered :: nil)).
    cancel (PtrArray.undef_seg data 1 2).
    entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply (palindrome_scan_state_112_false_extend filtered_l_2 i (k ÷ 2)); try assumption.
    split; lia.
Qed.

(* Break path with pal was 1: the mismatch flips pal to 0. *)
Lemma proof_of_reverse_delete_entail_wit_8_2 : reverse_delete_entail_wit_8_2.
Proof.
  pre_process.
  subst pal.
  pose proof (Zlength_nonneg filtered_l_2) as Hnn.
  assert (Hk2 : k ÷ 2 <= k) by (apply (Z.quot_le_upper_bound k 2 k); lia).
  assert (Hci : Znth i (c_string filtered_l_2) 0 = Znth i filtered_l_2 0)
    by (apply c_string_Znth_inside; unfold string_length; lia).
  assert (Hcj : Znth (k - 1 - i) (c_string filtered_l_2) 0 = Znth (k - 1 - i) filtered_l_2 0)
    by (apply c_string_Znth_inside; unfold string_length; lia).
  assert (Hmis : Znth i filtered_l_2 0 <> Znth (Zlength filtered_l_2 - 1 - i) filtered_l_2 0).
  { rewrite <- Hci. replace (Zlength filtered_l_2 - 1 - i) with (k - 1 - i) by lia.
    rewrite <- Hcj. exact PreH4. }
  assert (Hstate : palindrome_scan_state_112 filtered_l_2 (i + 1) 0).
  { apply palindrome_scan_state_112_step_mismatch; try assumption. split; lia. }
  Left.
  Exists filtered_l_2.
  split_pure_spatial.
  - unfold store_string.
    sep_apply (PtrArray.seg_single data 0 filtered).
    sep_apply (PtrArray.undef_missing_i_to_undef_seg_head data 0 2 ltac:(lia)).
    replace (0 + 1) with 1 by lia.
    cancel (CharArray.full s_pre (string_length s_l + 1) (c_string s_l)).
    cancel (CharArray.full c_pre (string_length c_l + 1) (c_string c_l)).
    cancel (CharArray.full filtered (string_length filtered_l_2 + 1) (c_string filtered_l_2)).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.seg data 0 1 (filtered :: nil)).
    cancel (PtrArray.undef_seg data 1 2).
    entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply (palindrome_scan_state_112_false_extend filtered_l_2 (i + 1) (k ÷ 2)); try assumption.
    split; lia.
Qed.

(* Normal loop-2 exit (i reached k/2), pal = 0. *)
Lemma proof_of_reverse_delete_entail_wit_8_3 : reverse_delete_entail_wit_8_3.
Proof.
  pre_process.
  subst pal.
  pose proof (Zlength_nonneg filtered_l_2) as Hnn.
  assert (Hik : i = k ÷ 2) by lia.
  Left.
  Exists filtered_l_2.
  split_pure_spatial.
  - unfold store_string.
    sep_apply (PtrArray.seg_single data 0 filtered).
    sep_apply (PtrArray.undef_missing_i_to_undef_seg_head data 0 2 ltac:(lia)).
    replace (0 + 1) with 1 by lia.
    cancel (CharArray.full s_pre (string_length s_l + 1) (c_string s_l)).
    cancel (CharArray.full c_pre (string_length c_l + 1) (c_string c_l)).
    cancel (CharArray.full filtered (string_length filtered_l_2 + 1) (c_string filtered_l_2)).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.seg data 0 1 (filtered :: nil)).
    cancel (PtrArray.undef_seg data 1 2).
    entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite <- Hik. assumption.
Qed.

(* Normal loop-2 exit (i reached k/2), pal = 1. *)
Lemma proof_of_reverse_delete_entail_wit_8_4 : reverse_delete_entail_wit_8_4.
Proof.
  pre_process.
  subst pal.
  pose proof (Zlength_nonneg filtered_l_2) as Hnn.
  assert (Hik : i = k ÷ 2) by lia.
  Right.
  Exists filtered_l_2.
  split_pure_spatial.
  - unfold store_string.
    sep_apply (PtrArray.seg_single data 0 filtered).
    sep_apply (PtrArray.undef_missing_i_to_undef_seg_head data 0 2 ltac:(lia)).
    replace (0 + 1) with 1 by lia.
    cancel (CharArray.full s_pre (string_length s_l + 1) (c_string s_l)).
    cancel (CharArray.full c_pre (string_length c_l + 1) (c_string c_l)).
    cancel (CharArray.full filtered (string_length filtered_l_2 + 1) (c_string filtered_l_2)).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.seg data 0 1 (filtered :: nil)).
    cancel (PtrArray.undef_seg data 1 2).
    entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite <- Hik. assumption.
Qed.

(* Assemble the final output (non-palindrome case, "False" row). *)
Lemma proof_of_reverse_delete_entail_wit_13_1 : reverse_delete_entail_wit_13_1.
Proof.
  pre_process.
  subst pal.
  assert (Hn : n = Zlength s_l) by (rewrite PreH5; unfold string_length; reflexivity).
  assert (Hfilt : filtered_l_2 = filter_not_in_z_112 s_l c_l).
  { apply filter_prefix_state_112_full. rewrite <- Hn. exact PreH20. }
  assert (Hksl : k = string_length filtered_l_2) by (rewrite PreH6; unfold string_length; reflexivity).
  assert (Hpal : pal_bool_112 filtered_l_2 = false).
  { apply palindrome_scan_state_112_false_full.
    replace (Zlength filtered_l_2 ÷ 2) with (k ÷ 2) by (rewrite PreH6; reflexivity).
    exact PreH21. }
  assert (Hrows : reverse_delete_rows_112 s_l c_l = c_string filtered_l_2 :: bool_row_112 false :: nil).
  { unfold reverse_delete_rows_112. rewrite <- Hfilt, Hpal. reflexivity. }
  pose proof (problem_112_spec_z_reverse_delete_rows_112 s_l c_l PreH16) as Hspec.
  pose proof (Zlength_reverse_delete_rows_112 s_l c_l) as Hzr.
  assert (Hp0 : Znth 0 (filtered :: truth :: nil) 0 = filtered) by reflexivity.
  assert (Hp1 : Znth 1 (filtered :: truth :: nil) 0 = truth) by reflexivity.
  assert (Hr0 : Znth 0 (reverse_delete_rows_112 s_l c_l) nil = c_string filtered_l_2)
    by (rewrite Hrows; reflexivity).
  assert (Hr1 : Znth 1 (reverse_delete_rows_112 s_l c_l) nil = bool_row_112 false)
    by (rewrite Hrows; reflexivity).
  assert (HzC : Zlength (c_string filtered_l_2) = string_length filtered_l_2 + 1)
    by (apply c_string_Zlength_112).
  assert (HzB : Zlength (bool_row_112 false) = 6) by (vm_compute; reflexivity).
  Left.
  Exists (reverse_delete_rows_112 s_l c_l) (filtered :: truth :: nil) filtered_l_2.
  split_pure_spatial.
  - unfold store_string.
    rewrite Hp0, Hp1, Hr0, Hr1, HzC, HzB.
    rewrite <- Hksl.
    rewrite <- PreH5.
    replace (1 + 1) with 2 by lia.
    simpl app.
    cancel (CharArray.full s_pre (n + 1) (c_string s_l)).
    cancel (CharArray.full c_pre (string_length c_l + 1) (c_string c_l)).
    cancel (CharArray.full filtered (k + 1) (c_string filtered_l_2)).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (CharArray.full truth 6 (bool_row_112 false)).
    cancel (PtrArray.seg data 0 2 (filtered :: truth :: nil)).
    entailer!.
  - split_pures; dump_pre_spatial;
      try exact Hzr; try exact Hspec; try assumption; try reflexivity; try lia.
Qed.

(* Assemble the final output (palindrome case, "True" row). *)
Lemma proof_of_reverse_delete_entail_wit_13_2 : reverse_delete_entail_wit_13_2.
Proof.
  pre_process.
  subst pal.
  assert (Hn : n = Zlength s_l) by (rewrite PreH5; unfold string_length; reflexivity).
  assert (Hfilt : filtered_l_2 = filter_not_in_z_112 s_l c_l).
  { apply filter_prefix_state_112_full. rewrite <- Hn. exact PreH20. }
  assert (Hksl : k = string_length filtered_l_2) by (rewrite PreH6; unfold string_length; reflexivity).
  assert (Hpal : pal_bool_112 filtered_l_2 = true).
  { apply palindrome_scan_state_112_true_full.
    replace (Zlength filtered_l_2 ÷ 2) with (k ÷ 2) by (rewrite PreH6; reflexivity).
    exact PreH21. }
  assert (Hrows : reverse_delete_rows_112 s_l c_l = c_string filtered_l_2 :: bool_row_112 true :: nil).
  { unfold reverse_delete_rows_112. rewrite <- Hfilt, Hpal. reflexivity. }
  pose proof (problem_112_spec_z_reverse_delete_rows_112 s_l c_l PreH16) as Hspec.
  pose proof (Zlength_reverse_delete_rows_112 s_l c_l) as Hzr.
  assert (Hp0 : Znth 0 (filtered :: truth :: nil) 0 = filtered) by reflexivity.
  assert (Hp1 : Znth 1 (filtered :: truth :: nil) 0 = truth) by reflexivity.
  assert (Hr0 : Znth 0 (reverse_delete_rows_112 s_l c_l) nil = c_string filtered_l_2)
    by (rewrite Hrows; reflexivity).
  assert (Hr1 : Znth 1 (reverse_delete_rows_112 s_l c_l) nil = bool_row_112 true)
    by (rewrite Hrows; reflexivity).
  assert (HzC : Zlength (c_string filtered_l_2) = string_length filtered_l_2 + 1)
    by (apply c_string_Zlength_112).
  assert (HzB : Zlength (bool_row_112 true) = 5) by (vm_compute; reflexivity).
  Right.
  Exists (reverse_delete_rows_112 s_l c_l) (filtered :: truth :: nil) filtered_l_2.
  split_pure_spatial.
  - unfold store_string.
    rewrite Hp0, Hp1, Hr0, Hr1, HzC, HzB.
    rewrite <- Hksl.
    rewrite <- PreH5.
    replace (1 + 1) with 2 by lia.
    simpl app.
    cancel (CharArray.full s_pre (n + 1) (c_string s_l)).
    cancel (CharArray.full c_pre (string_length c_l + 1) (c_string c_l)).
    cancel (CharArray.full filtered (k + 1) (c_string filtered_l_2)).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (CharArray.full truth 5 (bool_row_112 true)).
    cancel (PtrArray.seg data 0 2 (filtered :: truth :: nil)).
    entailer!.
  - split_pures; dump_pre_spatial;
      try exact Hzr; try exact Hspec; try assumption; try reflexivity; try lia.
Qed.

(* ===== Return obligations ===== *)

Lemma proof_of_reverse_delete_return_wit_1 : reverse_delete_return_wit_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2 data_2.
  split_pure_spatial.
  - cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (PtrArray.seg data_2 0 2 output_ptrs_2).
    cancel (CharArray.full (Znth 0 output_ptrs_2 0) (Zlength (Znth 0 output_rows_2 nil)) (Znth 0 output_rows_2 nil)).
    cancel (CharArray.undef_seg (Znth 0 output_ptrs_2 0) (Zlength (Znth 0 output_rows_2 nil)) (string_length s_l + 1)).
    cancel (CharArray.full (Znth 1 output_ptrs_2 0) (Zlength (Znth 1 output_rows_2 nil)) (Znth 1 output_rows_2 nil)).
    entailer!.
  - split_pures; dump_pre_spatial; auto; try lia.
    rewrite PreH10. rewrite Zlength_cons, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_reverse_delete_return_wit_2 : reverse_delete_return_wit_2.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2 data_2.
  split_pure_spatial.
  - cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (PtrArray.seg data_2 0 2 output_ptrs_2).
    cancel (CharArray.full (Znth 0 output_ptrs_2 0) (Zlength (Znth 0 output_rows_2 nil)) (Znth 0 output_rows_2 nil)).
    cancel (CharArray.undef_seg (Znth 0 output_ptrs_2 0) (Zlength (Znth 0 output_rows_2 nil)) (string_length s_l + 1)).
    cancel (CharArray.full (Znth 1 output_ptrs_2 0) (Zlength (Znth 1 output_rows_2 nil)) (Znth 1 output_rows_2 nil)).
    entailer!.
  - split_pures; dump_pre_spatial; auto; try lia.
    rewrite PreH10. rewrite Zlength_cons, Zlength_cons, Zlength_nil. lia.
Qed.

(* ===== Pure side conditions for function calls ===== *)

(* Argument bound for malloc_char_array(n + 1). *)
Lemma proof_of_reverse_delete_partial_solve_wit_2_pure : reverse_delete_partial_solve_wit_2_pure.
Proof.
  pre_process.
  pose proof (string_length_nonneg s_l).
  split_pures; dump_pre_spatial; lia.
Qed.

(* Precondition bounds for the strchr call inside loop 1. *)
Lemma proof_of_reverse_delete_partial_solve_wit_5_pure : reverse_delete_partial_solve_wit_5_pure.
Proof.
  pre_process.
  assert (Hrange : 0 <= i < string_length s_l) by lia.
  match goal with H : valid_reverse_delete_input_112 s_l c_l |- _ =>
    pose proof (valid_reverse_delete_input_112_s_char_range s_l c_l i H Hrange) as [Hlo Hhi] end.
  destruct Hlo as [Hlo1 Hlo2].
  split_pures; dump_pre_spatial; try assumption; try lia.
Qed.
