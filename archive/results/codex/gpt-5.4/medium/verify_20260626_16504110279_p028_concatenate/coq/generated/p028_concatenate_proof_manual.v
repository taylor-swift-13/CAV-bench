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
From SimpleC.EE.CAV.verify_20260626_16504110279_p028_concatenate Require Import p028_concatenate_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260626_16504110279_p028_concatenate.string_lib.
Require Import SimpleC.EE.CAV.verify_20260626_16504110279_p028_concatenate.deps.p028_concatenate.
Local Open Scope sac.

Ltac c28_row_facts :=
  match goal with
  | Hwf : rows_well_formed_28 ?rs ?n |- context[row_payload_z_28 (Znth ?i ?rs nil)] =>
      let Hrow := fresh "Hrow" in
      let Hvalid := fresh "Hvalid" in
      let Hascii := fresh "Hascii" in
      let Hlt := fresh "Hlt" in
      let Hlen := fresh "Hlen" in
      pose proof (rows_well_formed_28_row rs n i Hwf ltac:(lia))
        as [Hrow [Hvalid [Hascii [Hlt Hlen]]]]
  end.

Lemma proof_of_concatenate_safety_wit_1 : concatenate_safety_wit_1.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_2 : concatenate_safety_wit_2.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_3 : concatenate_safety_wit_3.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_4 : concatenate_safety_wit_4.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_5 : concatenate_safety_wit_5.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_6 : concatenate_safety_wit_6.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_7 : concatenate_safety_wit_7.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_8_split_goal_1 :
  concatenate_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  unfold store_string.
  rewrite <- PreH13, <- PreH9.
  entailer!.
  subst retval.
  assert (Hi_rows : 0 <= i < Zlength rows).
  {
    destruct PreH6 as [Hrows_len _].
    rewrite Hrows_len.
    lia.
  }
  pose proof (total_prefix_state_28_step rows i total
    (row_len_z_28 (Znth i rows nil)) PreH14 Hi_rows eq_refl) as Hstep.
  unfold total_prefix_state_28, concat_prefix_len_28 in Hstep.
  destruct Hstep as [_ Htotal].
  unfold row_len_z_28 in *.
  specialize (PreH7 (i + 1) ltac:(lia)).
  unfold concat_prefix_len_28 in PreH7.
  lia.
Qed.

Lemma proof_of_concatenate_safety_wit_8_split_goal_2 :
  concatenate_safety_wit_8_split_goal_2.
Proof.
  pre_process.
  unfold store_string.
  rewrite <- PreH13, <- PreH9.
  entailer!.
  subst retval.
  assert (0 <= total).
  {
    unfold total_prefix_state_28, concat_prefix_len_28 in PreH14.
    destruct PreH14 as [_ Htotal].
    subst total.
    pose proof (Zlength_nonneg (concat_prefix_payload_28 rows i)).
    lia.
  }
  pose proof (string_length_nonneg (row_payload_z_28 (Znth i rows nil))).
  lia.
Qed.

Lemma proof_of_concatenate_safety_wit_8 : concatenate_safety_wit_8.
Proof.
  unfold concatenate_safety_wit_8.
  left.
  intros.
  eapply coq_prop_andp_right.
  - unfold store_string.
    rewrite <- PreH13, <- PreH9.
    entailer!.
    subst retval.
    assert (0 <= total).
    {
      unfold total_prefix_state_28, concat_prefix_len_28 in PreH14.
      destruct PreH14 as [_ Htotal].
      subst total.
      pose proof (Zlength_nonneg (concat_prefix_payload_28 rows i)).
      lia.
    }
    pose proof (string_length_nonneg (row_payload_z_28 (Znth i rows nil))).
    lia.
  - subst retval.
    assert (Hi_rows : 0 <= i < Zlength rows).
    {
      destruct PreH6 as [Hrows_len _].
      rewrite Hrows_len.
      lia.
    }
    pose proof (total_prefix_state_28_step rows i total
      (row_len_z_28 (Znth i rows nil)) PreH14 Hi_rows eq_refl) as Hstep.
    unfold total_prefix_state_28, concat_prefix_len_28 in Hstep.
    destruct Hstep as [_ Htotal].
    unfold row_len_z_28 in *.
    specialize (PreH7 (i + 1) ltac:(lia)).
    unfold concat_prefix_len_28 in PreH7.
    lia.
Qed.

Lemma proof_of_concatenate_safety_wit_9 : concatenate_safety_wit_9.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_concatenate_safety_wit_10 : concatenate_safety_wit_10.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_11 : concatenate_safety_wit_11.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_12 : concatenate_safety_wit_12.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_13 : concatenate_safety_wit_13.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_14 : concatenate_safety_wit_14.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_15 : concatenate_safety_wit_15.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_safety_wit_16 : concatenate_safety_wit_16.
Proof. pre_process; entailer!; lia. Qed.

Lemma proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  apply total_prefix_state_28_initial.
Qed.

Lemma proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Proof.
  pre_process_default.
  c28_row_facts.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    unfold store_string.
    rewrite <- Hlen, <- Hrow.
    entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_3 : concatenate_entail_wit_3.
Proof.
  pre_process_default; try entailer!; try cancel; try lia.
  - eapply total_prefix_state_28_step; eauto.
    destruct PreH6 as [Hrows _].
    rewrite Hrows.
    lia.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
    rewrite sizeof_ptr.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_4 : concatenate_entail_wit_4.
Proof.
  pre_process_default.
  subst k_v.
  Exists (@nil Z).
  rewrite CharArray.full_empty.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval total).
  entailer!.
  - apply copy_prefix_state_28_initial.
  - assert (i = strings_size_pre) by lia.
    subst i.
    exact PreH8.
Qed.

Lemma proof_of_concatenate_entail_wit_5 : concatenate_entail_wit_5.
Proof.
  pre_process_default.
  c28_row_facts.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    match goal with
    | Hcopy : copy_prefix_state_28 _ _ _ ?out_l |- _ =>
        Exists out_l row_ptr
    end.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    unfold store_string.
    rewrite <- Hlen, <- Hrow.
    entailer!.
    - assert (Hi_room : 0 <= i < strings_size_pre) by lia.
      pose proof (copy_prefix_state_28_room rows strings_size_pre i k out_l
        total PreH7 PreH10 PreH11 Hi_room).
      unfold row_len_z_28 in *.
      lia.
Qed.

Lemma proof_of_concatenate_entail_wit_6 : concatenate_entail_wit_6.
Proof.
  pre_process_default.
  c28_row_facts.
  match goal with
  | Hcopy : copy_prefix_state_28 _ _ _ ?out_l |- _ =>
      Exists out_l
  end.
  unfold store_string.
  rewrite <- Hlen, <- Hrow.
  entailer!.
  - subst retval.
    rewrite Hlen.
    sep_apply_l_atomic (CharArray.full_split_to_seg row_ptr
      (string_length (row_payload_z_28 (Znth i rows nil)))
      (string_length (row_payload_z_28 (Znth i rows nil)) + 1)
      (Znth i rows nil)).
    + entailer!.
      apply string_length_nonneg.
    + rewrite Hrow.
      repeat rewrite row_payload_c_string_28.
      rewrite c_string_payload_prefix_28.
      rewrite c_string_payload_nul_28.
      sep_apply_l_atomic (CharArray.seg_to_full row_ptr 0
        (string_length (row_payload_z_28 (Znth i rows nil)))
        (row_payload_z_28 (Znth i rows nil))).
      sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_seg out k
        (k + string_length (row_payload_z_28 (Znth i rows nil))) total).
      * entailer!.
        pose proof (string_length_nonneg
          (row_payload_z_28 (Znth i rows nil))).
        assert (Hi_room : 0 <= i < strings_size_pre) by lia.
        pose proof (copy_prefix_state_28_room rows strings_size_pre i k out_l
          total PreH8 PreH14 PreH15 Hi_room).
        unfold row_len_z_28 in *.
        lia.
      * sep_apply_l_atomic (CharArray.undef_seg_to_undef_full out k
          (k + string_length (row_payload_z_28 (Znth i rows nil)))).
        replace (row_ptr + 0 * sizeof(CHAR)) with row_ptr by lia.
        replace (string_length (row_payload_z_28 (Znth i rows nil)) - 0)
          with (string_length (row_payload_z_28 (Znth i rows nil))) by lia.
        replace (k + string_length (row_payload_z_28 (Znth i rows nil)) - k)
          with (string_length (row_payload_z_28 (Znth i rows nil))) by lia.
        cancel.
  - subst retval. apply string_length_nonneg.
  - subst retval.
    assert (Hi_room : 0 <= i < strings_size_pre) by lia.
    pose proof (copy_prefix_state_28_room rows strings_size_pre i k out_l
      total PreH8 PreH14 PreH15 Hi_room).
    unfold row_len_z_28 in *.
    lia.
Qed.

Lemma proof_of_concatenate_entail_wit_7 : concatenate_entail_wit_7.
Proof.
  pre_process_default.
  Exists (out_l_2 ++ sublist 0 (j + 1) (row_payload_z_28 (Znth i rows nil))).
  replace (sublist 0 (j + 1) (row_payload_z_28 (Znth i rows nil)))
    with (sublist 0 j (row_payload_z_28 (Znth i rows nil))
      ++ Znth j (row_payload_z_28 (Znth i rows nil)) 0 :: nil).
  2:{
    rewrite <- sublist_split with (mid := j); try lia.
    replace (j + 1 - j) with 1 by lia.
    simpl.
    reflexivity.
  }
  sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_seg out (k + j)
    (k + j + 1) total).
  - entailer!; lia.
  - sep_apply_l_atomic (CharArray.full_merge_to_full out (k + j)
      (k + j + 1)
      (out_l_2 ++ sublist 0 j (row_payload_z_28 (Znth i rows nil)))
      (Znth j (row_payload_z_28 (Znth i rows nil)) 0 :: nil)).
    + rewrite Zlength_app, Zlength_sublist by lia.
      simpl. lia.
    + entailer!.
      * replace (j + 1) with (Zlength (sublist 0 (j + 1)
          (row_payload_z_28 (Znth i rows nil)))) by
          (rewrite Zlength_sublist by lia; lia).
        eapply copy_prefix_state_28_step with
          (bytes := sublist 0 (j + 1) (row_payload_z_28 (Znth i rows nil))).
        all: try exact PreH19.
        -- lia.
        -- reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_8 : concatenate_entail_wit_8.
Proof.
  pre_process_default.
  Exists (out_l_2 ++ row_payload_z_28 (Znth i rows nil)) len0_v.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows nil))
      (Znth i rows nil)) in Hmerge.
  rewrite <- PreH12 in Hmerge.
  rewrite PreH11 in Hmerge.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  pose proof (CharArray.full_merge_to_full out k (k + len)
    out_l_2 (row_payload_z_28 (Znth i rows nil))) as Houtmerge.
  replace (k + len - k) with len in Houtmerge by lia.
  sep_apply Houtmerge; try lia.
  entailer!.
  - eapply copy_prefix_state_28_step with
      (bytes := row_payload_z_28 (Znth i rows nil)).
    + exact PreH18.
    + destruct PreH13 as [Hrows _]. lia.
    + reflexivity.
Qed.

Lemma proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Proof.
  pre_process_default.
  Exists out_l_2.
  assert (Hout_len : k = Zlength out_l_2).
  {
    match goal with
    | Hcopy : copy_prefix_state_28 _ _ _ _ |- _ =>
        unfold copy_prefix_state_28 in Hcopy;
        tauto
    end.
  }
  rewrite <- Hout_len.
  entailer!.
Qed.
