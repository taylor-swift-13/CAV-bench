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
From SimpleC.EE.CAV.verify_20260627_10304812820_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260627_10304812820_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.

Lemma proof_of_check_dict_case_safety_wit_36_split_goal_1 : check_dict_case_safety_wit_36_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_36_split_goal_2 : check_dict_case_safety_wit_36_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_36 : check_dict_case_safety_wit_36.
Proof.
  left.
  pre_process_default.
  destruct PreH17 as [_ Hrows].
  specialize (Hrows k ltac:(lia)) as [Hlen _].
  entailer!.
Qed.

Lemma proof_of_check_dict_case_safety_wit_37_split_goal_1 : check_dict_case_safety_wit_37_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_37_split_goal_2 : check_dict_case_safety_wit_37_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_37 : check_dict_case_safety_wit_37.
Proof.
  left.
  pre_process_default.
  destruct PreH15 as [_ Hrows].
  specialize (Hrows k ltac:(lia)) as [Hlen _].
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_1 : check_dict_case_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  apply scan_state_z_initial.
Qed.

Lemma proof_of_check_dict_case_entail_wit_3_split_goal_spatial : check_dict_case_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_3 : check_dict_case_entail_wit_3.
Proof.
  left.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    keys_pre k dict_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth k rows nil)) (Znth k rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth k rows nil))
        (Znth k rows nil)).
    entailer!;
      try match goal with
      | Hwf : rows_well_formed_z ?rows ?n |- _ =>
          destruct Hwf as [_ Hrows];
          specialize (Hrows k ltac:(lia));
          destruct Hrows as [Hlen _];
          lia
      end.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_split_goal_1 : check_dict_case_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5 : check_dict_case_entail_wit_5.
Proof.
  right.
  pre_process_default.
  entailer!.
  destruct PreH5 as [_ Hrows].
  specialize (Hrows k ltac:(lia)) as [Hlen _].
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_1 : check_dict_case_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_1 : check_dict_case_entail_wit_6_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  eapply invalid_char_seen_intro; eauto; try lia.
  unfold letter_char_z, lower_char_z, upper_char_z.
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_1 : check_dict_case_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_2 : check_dict_case_entail_wit_6_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  eapply invalid_char_seen_intro; eauto; try lia.
  unfold letter_char_z, lower_char_z, upper_char_z.
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_3_split_goal_1 : check_dict_case_entail_wit_6_3_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_3 : check_dict_case_entail_wit_6_3.
Proof.
  right.
  pre_process_default.
  entailer!.
  eapply invalid_char_seen_intro; eauto; try lia.
  unfold letter_char_z, lower_char_z, upper_char_z.
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_1 : check_dict_case_entail_wit_7_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1 : check_dict_case_entail_wit_7_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  eapply mixed_case_seen_upper_intro; eauto; try lia.
  unfold upper_char_z.
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_1 : check_dict_case_entail_wit_7_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2 : check_dict_case_entail_wit_7_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  eapply mixed_case_seen_lower_intro; eauto; try lia.
  unfold lower_char_z.
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_1 : check_dict_case_entail_wit_8_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_2 : check_dict_case_entail_wit_8_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_1 : check_dict_case_entail_wit_8_1.
Proof.
  right.
  pre_process_default.
  split.
  - eapply scan_state_z_lower_step; eauto; try lia.
    unfold lower_char_z.
    lia.
  - destruct PreH17 as [_ Hrows].
    specialize (Hrows k ltac:(lia)) as [Hlen [Hlast _]].
    assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
    split.
    + change (i + 1 < Zlength (Znth k rows nil)).
      lia.
    + exact H.
Qed.

Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_1 : check_dict_case_entail_wit_8_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_2 : check_dict_case_entail_wit_8_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_2 : check_dict_case_entail_wit_8_2.
Proof.
  right.
  pre_process_default.
  split.
  - eapply scan_state_z_upper_step; eauto; try lia.
    unfold upper_char_z.
    lia.
  - destruct PreH15 as [_ Hrows].
    specialize (Hrows k ltac:(lia)) as [Hlen [Hlast _]].
    assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
    split.
    + change (i + 1 < Zlength (Znth k rows nil)).
      lia.
    + exact H.
Qed.

Lemma proof_of_check_dict_case_entail_wit_9_split_goal_1 : check_dict_case_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9_split_goal_spatial : check_dict_case_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9 : check_dict_case_entail_wit_9.
Proof.
  right.
  pre_process_default.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  split.
  - eapply scan_state_z_finish_row; eauto; lia.
  - entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_11_split_goal_1 : check_dict_case_entail_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_11 : check_dict_case_entail_wit_11.
Proof.
  right.
  pre_process_default.
  assert (k = dict_size_pre) by lia.
  subst k.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_1 : check_dict_case_return_wit_1.
Proof.
  right.
  pre_process_default.
  split.
  - split.
    + vm_compute.
      reflexivity.
    + eapply problem_95_spec_z_success; eauto.
      eapply scan_state_z_done_uniform; eauto.
  - exact H.
Qed.

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof.
  left.
  pre_process_default.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr in H.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  assert (Hreorder :
    CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows **
    ((keys_pre + k * 4) # Ptr |-> row_ptr) **
    CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)
    |-- ((keys_pre + k * 4) # Ptr |-> row_ptr) **
        CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil) **
        CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows).
  {
    sepcon_assoc_change.
    cancel.
  }
  pose proof (Hreorder m H) as Hreordered.
  pose proof (Hmerge ltac:(lia) m Hreordered) as Hfull.
  rewrite replace_Znth_Znth in Hfull by lia.
  split.
  - split.
    + vm_compute.
      reflexivity.
    + eapply problem_95_spec_z_mixed; eauto.
  - exact Hfull.
Qed.

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof.
  left.
  pre_process_default.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr in H.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  assert (Hreorder :
    CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows **
    ((keys_pre + k * 4) # Ptr |-> row_ptr) **
    CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)
    |-- ((keys_pre + k * 4) # Ptr |-> row_ptr) **
        CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil) **
        CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows).
  {
    sepcon_assoc_change.
    cancel.
  }
  pose proof (Hreorder m H) as Hreordered.
  pose proof (Hmerge ltac:(lia) m Hreordered) as Hfull.
  rewrite replace_Znth_Znth in Hfull by lia.
  split.
  - split.
    + vm_compute.
      reflexivity.
    + eapply problem_95_spec_z_invalid; eauto.
  - exact Hfull.
Qed.

Lemma proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Proof.
  left.
  pre_process_default.
  split.
  - split.
    + vm_compute.
      reflexivity.
    + apply (problem_95_spec_z_empty rows dict_size_pre); assumption.
  - exact H.
Qed.
