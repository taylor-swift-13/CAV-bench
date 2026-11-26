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
From SimpleC.EE.CAV.verify_20260709_12002416478_p007_filter_by_substring Require Import p007_filter_by_substring_goal.
From SimpleC.EE.CAV.verify_20260709_12002416478_p007_filter_by_substring Require Import p007_filter_by_substring_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p007_filter_by_substring.
Require Import p007_filter_by_substring_lib.
Local Open Scope sac.

Lemma proof_of_filter_by_substring_entail_wit_1 : filter_by_substring_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  unfold filter_substring_state_7, filter_substring_prefix_7.
  simpl.
  sep_apply PtrArray.undef_full_to_undef_seg.
  entailer!.
  - unfold store_string.
    rewrite PtrArray.seg_empty.
    entailer!.
  - apply Zlength_nonneg.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_2 : filter_by_substring_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    Exists output_ptrs_2.
    Exists output_rows_2.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    destruct PreH8 as [Hrows_len Hrows_wf].
    pose proof (Hrows_wf i ltac:(lia)) as Hrow.
    destruct Hrow as [Heqrow [Hvalidrow Hboundrow]].
    rewrite Heqrow.
    unfold store_string, string_length.
    set (payload := row_payload_z_7 (Znth i rows nil)).
    assert (Hpayload : row_payload_z_7 (c_string payload) = payload).
    {
      change (row_payload_z_7 (c_string payload) = payload).
      unfold row_payload_z_7.
      rewrite c_string_Zlength.
      unfold naive_C_Rules.string_length.
      rewrite Zlength_correct.
      replace (Z.to_nat (Z.of_nat (Datatypes.length payload) + 1 - 1)) with (Datatypes.length payload) by lia.
      unfold c_string.
      rewrite firstn_app.
      rewrite firstn_all.
      simpl.
      rewrite Nat.sub_diag.
      simpl.
      rewrite app_nil_r.
      reflexivity.
    }
    rewrite Hpayload.
    subst payload.
    replace (Zlength (c_string (row_payload_z_7 (Znth i rows nil)))) with
      (Zlength (row_payload_z_7 (Znth i rows nil)) + 1).
    2:{ symmetry. apply c_string_Zlength. }
    entailer!.
    split; [exact Hrows_len | exact Hrows_wf].
Qed.

Lemma proof_of_filter_by_substring_entail_wit_3_1 : filter_by_substring_entail_wit_3_1.
Proof.
  pre_process.
  destruct PreH11 as [Hrows_len Hrows_wf].
  pose proof (Hrows_wf i ltac:(lia)) as Hrow.
  destruct Hrow as [Heqrow [Hvalidrow Hboundrow]].
  pose proof (strstr_result_nonzero_contains_substring_true
    (row_payload_z_7 (Znth i rows nil)) substring_l retval row_ptr
    Hvalidrow PreH12 PreH2 PreH1) as Hhit.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  Exists (output_ptrs_2 ++ row_ptr :: nil).
  Exists (output_rows_2 ++ Znth i rows nil :: nil).
  set (payload := row_payload_z_7 (Znth i rows nil)).
  assert (Heqrow' : Znth i rows nil = c_string payload).
  { unfold payload. exact Heqrow. }
  rewrite <- Heqrow'.
  replace (string_length payload + 1) with
    (Zlength (Znth i rows nil)).
  2:{ rewrite Heqrow'. rewrite c_string_Zlength. reflexivity. }
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  unfold store_string.
  entailer!.
  - eapply filter_substring_state_7_step_hit; eauto; lia.
  - change (output_ptrs_2 +:: row_ptr) with (output_ptrs_2 ++ row_ptr :: nil).
    rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH16. lia.
  - change (output_rows_2 +:: Znth i rows nil) with (output_rows_2 ++ Znth i rows nil :: nil).
    rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH15. lia.
  - split; [exact Hrows_len | exact Hrows_wf].
Qed.

Lemma proof_of_filter_by_substring_entail_wit_3_2 : filter_by_substring_entail_wit_3_2.
Proof.
  pre_process.
  destruct PreH11 as [Hrows_len Hrows_wf].
  pose proof (Hrows_wf i ltac:(lia)) as Hrow.
  destruct Hrow as [Heqrow [Hvalidrow Hboundrow]].
  pose proof (strstr_result_zero_contains_substring_false
    (row_payload_z_7 (Znth i rows nil)) substring_l retval row_ptr
    Hvalidrow PreH12 PreH2 PreH1) as Hmiss.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  set (payload := row_payload_z_7 (Znth i rows nil)).
  assert (Heqrow' : Znth i rows nil = c_string payload).
  { unfold payload. exact Heqrow. }
  rewrite <- Heqrow'.
  replace (string_length payload + 1) with
    (Zlength (Znth i rows nil)).
  2:{ rewrite Heqrow'. rewrite c_string_Zlength. reflexivity. }
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  - eapply filter_substring_state_7_step_miss; eauto; lia.
  - split; [exact Hrows_len | exact Hrows_wf].
Qed.

Lemma proof_of_filter_by_substring_return_wit_1 : filter_by_substring_return_wit_1.
Proof.
  left.
  intros substring_pre strings_size_pre strings_pre substring_l rows data_2 output_ptrs_2
    output_rows_2 out output_size_2 i
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    PreH13 PreH14 PreH15.
  destruct PreH9 as [Hrows_len Hrows_wf].
  assert (Hi_eq : i = strings_size_pre) by lia.
  assert (Hi_rows : i = Zlength rows).
  { rewrite Hi_eq. symmetry. exact Hrows_len. }
  Exists data_2.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists output_size_2.
  entailer!.
  - pose proof PreH14 as Hstate.
    rewrite Hi_rows in Hstate.
    exact (filter_substring_state_7_complete rows substring_l output_rows_2 Hstate).
Qed.

Lemma proof_of_filter_by_substring_partial_solve_wit_3_pure_split_goal_1 : filter_by_substring_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  destruct PreH17 as [_ Hrows_wf].
  pose proof (Hrows_wf i ltac:(lia)) as Hrow.
  destruct Hrow as [_ [Hvalidrow _]].
  exact Hvalidrow.
Qed.

Lemma proof_of_filter_by_substring_partial_solve_wit_3_pure_split_goal_2 : filter_by_substring_partial_solve_wit_3_pure_split_goal_2.
Proof.
  pre_process.
  entailer!.
  destruct PreH17 as [_ Hrows_wf].
  pose proof (Hrows_wf i ltac:(lia)) as Hrow.
  destruct Hrow as [_ [_ Hboundrow]].
  exact Hboundrow.
Qed.

Lemma proof_of_filter_by_substring_partial_solve_wit_3_pure : filter_by_substring_partial_solve_wit_3_pure.
Proof.
  pre_process.
  entailer!.
  - destruct PreH7 as [_ Hrows_wf].
    pose proof (Hrows_wf i ltac:(lia)) as Hrow.
    destruct Hrow as [_ [Hvalidrow _]].
    exact Hvalidrow.
  - destruct PreH7 as [_ Hrows_wf].
    pose proof (Hrows_wf i ltac:(lia)) as Hrow.
    destruct Hrow as [_ [_ Hboundrow]].
    exact Hboundrow.
Qed.
