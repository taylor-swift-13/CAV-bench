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
From SimpleC.EE.CAV.verify_20260626_19175421581_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260626_19175421581_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.

Lemma proof_of_check_dict_case_safety_wit_31 : check_dict_case_safety_wit_31.
Proof.
  left. pre_process_default.
  unfold scan_state_z in PreH17.
  destruct PreH17 as [_ [_ [_ [Hislower [_ _]]]]].
  entailer!; lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_32 : check_dict_case_safety_wit_32.
Proof.
  left. pre_process_default.
  unfold scan_state_z in PreH19.
  destruct PreH19 as [_ [_ [_ [_ [Hisupper _]]]]].
  entailer!; lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_37 : check_dict_case_safety_wit_37.
Proof.
  left. pre_process_default.
  destruct PreH18 as [_ Hrow].
  specialize (Hrow k (conj PreH13 PreH14)) as [Hrowlen _].
  entailer!; lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_38 : check_dict_case_safety_wit_38.
Proof.
  left. pre_process_default.
  destruct PreH16 as [_ Hrow].
  specialize (Hrow k (conj PreH11 PreH12)) as [Hrowlen _].
  entailer!; lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof.
  right. pre_process_default.
  assert (problem_95_spec_z rows 0) as Hspec.
  { apply problem_95_spec_z_empty with (dict_size := dict_size_pre); auto. }
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  right. pre_process_default.
  assert (scan_state_z rows 0 0 0 0) as Hscan.
  { apply scan_state_z_initial. }
  entailer!.
Qed.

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
      match goal with
      | H : forall r : Z, 0 <= r < ?n ->
            0 < Zlength (Znth r ?rows nil) <= 100 /\ _,
        Hr : 0 <= ?r < ?n |- _ => destruct (H r Hr); lia
      end.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5 : check_dict_case_entail_wit_5.
Proof.
  right. pre_process_default.
  destruct PreH6 as [_ Hrow].
  destruct (Hrow k (conj PreH1 PreH2)) as [Hlen _].
  entailer!; lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_1 : check_dict_case_entail_wit_6_1.
Proof.
  right. pre_process_default.
  assert (Hbad : invalid_char_seen_z rows k i).
  { eapply invalid_char_seen_intro; eauto.
    intros [Hupper | Hlower]; unfold upper_char_z, lower_char_z in *; lia. }
  assert (Hspec : problem_95_spec_z rows 0).
  { eapply problem_95_spec_z_invalid; eauto. }
  assert (Hi_lt : i < Zlength (Znth k rows nil) - 1).
  { destruct PreH13 as [_ Hrow].
    destruct (Hrow k (conj PreH8 PreH9)) as [_ [Hlast _]].
    assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
    lia. }
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_2 : check_dict_case_entail_wit_6_2.
Proof.
  right. pre_process_default.
  assert (Hbad : invalid_char_seen_z rows k i).
  { eapply invalid_char_seen_intro; eauto.
    intros [Hupper | Hlower]; unfold upper_char_z, lower_char_z in *; lia. }
  assert (Hspec : problem_95_spec_z rows 0).
  { eapply problem_95_spec_z_invalid; eauto. }
  assert (Hi_lt : i < Zlength (Znth k rows nil) - 1).
  { destruct PreH10 as [_ Hrow].
    destruct (Hrow k (conj PreH5 PreH6)) as [_ [Hlast _]].
    assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
    lia. }
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_3 : check_dict_case_entail_wit_6_3.
Proof.
  right. pre_process_default.
  assert (Hbad : invalid_char_seen_z rows k i).
  { eapply invalid_char_seen_intro; eauto.
    intros [Hupper | Hlower]; unfold upper_char_z, lower_char_z in *; lia. }
  assert (Hspec : problem_95_spec_z rows 0).
  { eapply problem_95_spec_z_invalid; eauto. }
  assert (Hi_lt : i < Zlength (Znth k rows nil) - 1).
  { destruct PreH12 as [_ Hrow].
    destruct (Hrow k (conj PreH7 PreH8)) as [_ [Hlast _]].
    assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
    lia. }
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_7_1 : check_dict_case_entail_wit_7_1.
Proof.
  right. pre_process_default.
  assert (Hscan : scan_state_z rows k (i + 1) 1 isupper).
  { eapply scan_state_z_lower_step; eauto; try lia.
    unfold lower_char_z; lia. }
  assert (Hi_lt : i + 1 < Zlength (Znth k rows nil)).
  { destruct PreH18 as [_ Hrow].
    destruct (Hrow k (conj PreH13 PreH14)) as [_ [Hlast _]].
    assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
    lia. }
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_7_2 : check_dict_case_entail_wit_7_2.
Proof.
  right. pre_process_default.
  assert (Hscan : scan_state_z rows k (i + 1) islower 1).
  { eapply scan_state_z_upper_step; eauto; try lia.
    unfold upper_char_z; lia. }
  assert (Hi_lt : i + 1 < Zlength (Znth k rows nil)).
  { destruct PreH16 as [_ Hrow].
    destruct (Hrow k (conj PreH11 PreH12)) as [_ [Hlast _]].
    assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
    lia. }
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_8 : check_dict_case_entail_wit_8.
Proof.
  left.
  pre_process_default.
  unfold StorePtrAsElement.storeA.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)).
  assert (Hs : scan_state_z rows (k + 1) 0 islower isupper).
  { eapply scan_state_z_finish_row; eauto. }
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  sep_apply (derivable1_sepcon_comm
    (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
    (((keys_pre + (k * sizeof(PTR)))) # Ptr |-> row_ptr)).
  rewrite derivable1_sepcon_assoc1.
  sep_apply (derivable1_sepcon_comm
    (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil))
    (((keys_pre + (k * sizeof(PTR)))) # Ptr |-> row_ptr)).
  rewrite derivable1_sepcon_assoc1.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_9 : check_dict_case_entail_wit_9.
Proof.
  right. pre_process_default.
  assert (k = dict_size_pre) by lia.
  subst k.
  assert (Huniform : rows_have_uniform_case_z rows).
  { eapply scan_state_z_done_uniform; eauto. }
  assert (Hspec : problem_95_spec_z rows 1).
  { eapply problem_95_spec_z_success; eauto; lia. }
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof.
  left.
  pre_process_default.
  assert (Hmix : mixed_case_seen_z rows k (i + 1)).
  { eapply mixed_case_seen_lower_intro; eauto; try lia.
    unfold lower_char_z; lia. }
  assert (Hspec : problem_95_spec_z rows 0).
  { eapply problem_95_spec_z_mixed; eauto. }
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  match type of H with
  | (?A ** ?B) m =>
      pose proof H as Hsp;
      rewrite (logic_equiv_sepcon_comm A B) in Hsp
  end.
  rewrite sizeof_ptr in Hsp.
  pose proof (Hmerge (conj PreH13 PreH14) m Hsp) as Hfull.
  rewrite replace_Znth_Znth in Hfull by lia.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof.
  left.
  unfold StorePtrAsElement.storeA.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)).
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  sep_apply (derivable1_sepcon_comm
    (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
    (((keys_pre + (k * sizeof(PTR)))) # Ptr |-> row_ptr)).
  rewrite derivable1_sepcon_assoc1.
  sep_apply (derivable1_sepcon_comm
    (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil))
    (((keys_pre + (k * sizeof(PTR)))) # Ptr |-> row_ptr)).
  rewrite derivable1_sepcon_assoc1.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  pre_process_default.
  assert (Hmix : mixed_case_seen_z rows k (i + 1)).
  { eapply mixed_case_seen_upper_intro; eauto; try lia.
    unfold upper_char_z; lia. }
  assert (Hspec : problem_95_spec_z rows 0).
  { eapply problem_95_spec_z_mixed; eauto. }
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Proof.
  left.
  unfold StorePtrAsElement.storeA.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)).
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  sep_apply (derivable1_sepcon_comm
    (CharPtrArray2.missing_i keys_pre dict_size_pre k row_ptr rows)
    (((keys_pre + (k * sizeof(PTR)))) # Ptr |-> row_ptr)).
  rewrite derivable1_sepcon_assoc1.
  sep_apply (derivable1_sepcon_comm
    (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil))
    (((keys_pre + (k * sizeof(PTR)))) # Ptr |-> row_ptr)).
  rewrite derivable1_sepcon_assoc1.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  pre_process_default.
  entailer!.
Qed.
