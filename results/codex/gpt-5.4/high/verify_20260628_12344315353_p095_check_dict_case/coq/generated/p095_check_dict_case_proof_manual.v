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
From SimpleC.EE.CAV.verify_20260628_12344315353_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260628_12344315353_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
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
  pre_process_default.
  pose proof (PreH10 k ltac:(lia)) as [Hshape _].
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_1_split_goal_1 : check_dict_case_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof.
  left.
  pre_process_default.
  destruct PreH4 as [Hlen _].
  rewrite PreH1 in Hlen.
  apply Zlength_nil_inv in Hlen.
  subst rows.
  entailer!.
  unfold rows_well_formed_z.
  rewrite Zlength_nil.
  split.
  - lia.
  - intros k Hk. lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_1 : check_dict_case_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_2 : check_dict_case_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_3 : check_dict_case_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_4 : check_dict_case_entail_wit_2_split_goal_4.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  left.
  pre_process_default.
  entailer!.
  - unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z, scanned_has_upper_z.
    unfold scanned_char_z, scanned_position_z.
    repeat split; try lia.
    + intro H;
      exfalso.
      destruct H as [r [j [Hsc _]]].
      destruct Hsc as [Hr [Hpos Hj]].
      destruct Hpos as [[Hr0 _] | [_ Hj0]]; lia.
    + intro H;
      exfalso.
      destruct H as [r [j [Hsc _]]].
      destruct Hsc as [Hr [Hpos Hj]].
      destruct Hpos as [[Hr0 _] | [_ Hj0]]; lia.
  - destruct PreH4 as [_ Hwf].
    intros r j Hrj.
    destruct (Hwf r ltac:(destruct Hrj as [[[? ?] ?] ?]; lia)) as [_ [_ Hchars]].
    apply Hchars.
    destruct Hrj as [[[Hr0 Hr1] Hj0] Hj1].
    unfold payload_index_z.
    lia.
  - destruct PreH4 as [_ Hwf].
    intros r Hr.
    destruct (Hwf r Hr) as [Hshape [Hlast _]].
    exact (conj Hshape Hlast).
  - destruct PreH4 as [Hlen _].
    exact Hlen.
Qed.

Lemma proof_of_check_dict_case_entail_wit_3_split_goal_1 : check_dict_case_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_3_split_goal_spatial : check_dict_case_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_3 : check_dict_case_entail_wit_3.
Proof.
  left.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    keys_pre k dict_size_pre rows).
  dump_pre_spatial; lia.
  Intros row_ptr.
  Exists row_ptr.
  unfold StorePtrAsElement.storeA.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)).
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4_split_goal_1 : check_dict_case_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Proof.
  left.
  pre_process_default.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_split_goal_1 : check_dict_case_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_split_goal_2 : check_dict_case_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5 : check_dict_case_entail_wit_5.
Proof.
  left.
  pre_process_default.
  pose proof (PreH8 k ltac:(lia)) as [Hshape _].
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_1 : check_dict_case_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_2 : check_dict_case_entail_wit_6_1_split_goal_2.
Proof.
  pre_process_default.
  unfold invalid_char_seen_z, payload_index_z, letter_char_z, upper_char_z, lower_char_z.
  repeat split; try lia;
    try (destruct (PreH16 k ltac:(lia)) as [_ Hlast];
         destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq];
         [exfalso; rewrite Heq in PreH2; rewrite Hlast in PreH2; lia | lia]);
    try (intro Hletter; destruct Hletter as [Hup | Hlow]; lia).
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_spatial : check_dict_case_entail_wit_6_1_split_goal_spatial.
Proof.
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
  cancel.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_1 : check_dict_case_entail_wit_6_1.
Proof.
  left.
  pre_process_default.
  entailer!.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth k rows nil)) (Znth k rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth k rows nil))
        (Znth k rows nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - unfold invalid_char_seen_z, payload_index_z, letter_char_z, upper_char_z, lower_char_z.
    repeat split; try lia;
      try (destruct (PreH15 k ltac:(lia)) as [_ Hlast];
           destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq];
           [exfalso; rewrite Heq in PreH1; rewrite Hlast in PreH1; lia | lia]);
      try (intro Hletter; destruct Hletter as [Hup | Hlow]; lia).
Admitted.

Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_1 : check_dict_case_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_2 : check_dict_case_entail_wit_6_2_split_goal_2.
Proof.
  pre_process_default.
  unfold invalid_char_seen_z, payload_index_z, letter_char_z, upper_char_z, lower_char_z.
  repeat split; try lia;
    try (destruct (PreH13 k ltac:(lia)) as [_ Hlast];
         destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq];
         [exfalso; rewrite Heq in PreH3; rewrite Hlast in PreH3; congruence | lia]);
    try (intro Hletter; destruct Hletter as [Hup | Hlow]; lia).
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_spatial : check_dict_case_entail_wit_6_2_split_goal_spatial.
Proof.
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
  cancel.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_2 : check_dict_case_entail_wit_6_2.
Proof.
  left.
  pre_process_default.
  entailer!.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth k rows nil)) (Znth k rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth k rows nil))
        (Znth k rows nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - unfold invalid_char_seen_z, payload_index_z, letter_char_z, upper_char_z, lower_char_z.
    repeat split; try lia;
      try (destruct (PreH12 k ltac:(lia)) as [_ Hlast];
           destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq];
           [exfalso; rewrite Heq in PreH2; rewrite Hlast in PreH2; congruence | lia]);
      try (intro Hletter; destruct Hletter as [Hup | Hlow]; lia).
Admitted.

Lemma proof_of_check_dict_case_entail_wit_6_3_split_goal_1 : check_dict_case_entail_wit_6_3_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_3_split_goal_2 : check_dict_case_entail_wit_6_3_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_3_split_goal_spatial : check_dict_case_entail_wit_6_3_split_goal_spatial.
Proof.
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
  cancel.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_3 : check_dict_case_entail_wit_6_3.
Proof.
  left.
  pre_process_default.
  entailer!.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth k rows nil)) (Znth k rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth k rows nil))
        (Znth k rows nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - unfold invalid_char_seen_z, payload_index_z, letter_char_z, upper_char_z, lower_char_z.
    repeat split; try lia;
      try (destruct (PreH13 k ltac:(lia)) as [_ Hlast];
           destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq];
           [exfalso; rewrite Heq in PreH4; rewrite Hlast in PreH4; congruence | lia]);
      try (intro Hletter; destruct Hletter as [Hup | Hlow]; lia).
Admitted.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_1 : check_dict_case_entail_wit_7_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_2 : check_dict_case_entail_wit_7_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_spatial : check_dict_case_entail_wit_7_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1 : check_dict_case_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_1 : check_dict_case_entail_wit_7_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_2 : check_dict_case_entail_wit_7_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_spatial : check_dict_case_entail_wit_7_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2 : check_dict_case_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_1 : check_dict_case_entail_wit_8_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_2 : check_dict_case_entail_wit_8_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_3 : check_dict_case_entail_wit_8_1_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_1 : check_dict_case_entail_wit_8_1.
Proof.
  left.
  pre_process_default.
  entailer!.
  - assert (Hislower0 : islower = 0) by lia.
    assert (Hi_payload : i < Zlength (Znth k rows nil) - 1).
    {
      destruct (PreH18 k ltac:(lia)) as [_ Hlast].
      destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq].
      - exfalso. rewrite Heq in PreH8. rewrite Hlast in PreH8. congruence.
      - lia.
    }
    assert (Hchar_step : forall r j,
      scanned_char_z rows k (i + 1) r j <->
      scanned_char_z rows k i r j \/ (r = k /\ j = i)).
    {
      intros r j.
      unfold scanned_char_z, scanned_position_z.
      split; intro Hsc.
      - destruct Hsc as [Hr [Hpos Hj]].
        destruct Hpos as [[Hr0 Hr1] | [Hr_eq [Hj0 Hjlt]]].
        + left. split; [exact Hr |]. split.
          * left. split; lia.
          * exact Hj.
        + assert (j < i \/ j = i) by lia.
          destruct H as [Hlt | Heq].
          * left. split; [exact Hr |]. split.
            -- right. split; [exact Hr_eq | lia].
            -- exact Hj.
          * right. split; assumption.
      - destruct Hsc as [Hold | [Hr_eq Hj_eq]].
        + destruct Hold as [Hr [Hpos Hj]].
          split; [exact Hr |]. split.
          * destruct Hpos as [[Hr0 Hr1] | [Hr_eq' [Hj0 Hjlt]]].
            -- left. split; lia.
            -- right. split; [exact Hr_eq' | lia].
          * exact Hj.
        + subst r j.
          split; [lia |]. split.
          * right. split; [reflexivity | lia].
          * exact Hi_payload.
    }
    unfold scan_state_z in *.
    destruct PreH20 as [Hall [Hlower [Hupper [Hlow_rng [Hup_rng Hsum]]]]].
    destruct Hlower as [Hlower1 Hlower2].
    destruct Hupper as [Hupper1 Hupper2].
    subst islower.
    repeat split.
    + intros r j Hsc.
      destruct (Hchar_step r j) as [Hstep _].
      destruct (Hstep Hsc) as [Hold | [Hr_eq Hj_eq]].
      * apply Hall. exact Hold.
      * subst r j. left. unfold upper_char_z. lia.
    + intro H. discriminate.
    + intro H.
      exfalso.
      destruct H as [r [j [Hsc Hlow]]].
      destruct (Hchar_step r j) as [Hstep _].
      destruct (Hstep Hsc) as [Hold | [Hr_eq Hj_eq]].
      * pose proof (Hlower2 (ex_intro _ r (ex_intro _ j (conj Hold Hlow)))) as Hbad.
        lia.
      * subst r j. unfold lower_char_z in Hlow. lia.
    + intros _.
      exists k, i. split.
      * destruct (Hchar_step k i) as [_ Hstep].
        apply Hstep. right. split; reflexivity.
      * unfold upper_char_z. lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
  - destruct (PreH18 k ltac:(lia)) as [_ Hlast].
    destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq].
    + exfalso. rewrite Heq in PreH8. rewrite Hlast in PreH8. congruence.
    + lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_1 : check_dict_case_entail_wit_8_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_2 : check_dict_case_entail_wit_8_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_3 : check_dict_case_entail_wit_8_2_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_2 : check_dict_case_entail_wit_8_2.
Proof.
  left.
  pre_process_default.
  entailer!.
  - assert (Hisupper0 : isupper = 0) by lia.
    assert (Hi_payload : i < Zlength (Znth k rows nil) - 1).
    {
      destruct (PreH20 k ltac:(lia)) as [_ Hlast].
      destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq].
      - exfalso. rewrite Heq in PreH10. rewrite Hlast in PreH10. congruence.
      - lia.
    }
    assert (Hchar_step : forall r j,
      scanned_char_z rows k (i + 1) r j <->
      scanned_char_z rows k i r j \/ (r = k /\ j = i)).
    {
      intros r j.
      unfold scanned_char_z, scanned_position_z.
      split; intro Hsc.
      - destruct Hsc as [Hr [Hpos Hj]].
        destruct Hpos as [[Hr0 Hr1] | [Hr_eq [Hj0 Hjlt]]].
        + left. split; [exact Hr |]. split.
          * left. split; lia.
          * exact Hj.
        + assert (j < i \/ j = i) by lia.
          destruct H as [Hlt | Heq].
          * left. split; [exact Hr |]. split.
            -- right. split; [exact Hr_eq | lia].
            -- exact Hj.
          * right. split; assumption.
      - destruct Hsc as [Hold | [Hr_eq Hj_eq]].
        + destruct Hold as [Hr [Hpos Hj]].
          split; [exact Hr |]. split.
          * destruct Hpos as [[Hr0 Hr1] | [Hr_eq' [Hj0 Hjlt]]].
            -- left. split; lia.
            -- right. split; [exact Hr_eq' | lia].
          * exact Hj.
        + subst r j.
          split; [lia |]. split.
          * right. split; [reflexivity | lia].
          * exact Hi_payload.
    }
    unfold scan_state_z in *.
    destruct PreH22 as [Hall [Hlower [Hupper [Hlow_rng [Hup_rng Hsum]]]]].
    destruct Hlower as [Hlower1 Hlower2].
    destruct Hupper as [Hupper1 Hupper2].
    subst isupper.
    repeat split.
    + intros r j Hsc.
      destruct (Hchar_step r j) as [Hstep _].
      destruct (Hstep Hsc) as [Hold | [Hr_eq Hj_eq]].
      * apply Hall. exact Hold.
      * subst r j. right. unfold lower_char_z. lia.
    + intros _.
      exists k, i. split.
      * destruct (Hchar_step k i) as [_ Hstep].
        apply Hstep. right. split; reflexivity.
      * unfold lower_char_z. lia.
    + intro H. discriminate.
    + intro H.
      exfalso.
      destruct H as [r [j [Hsc Hup]]].
      destruct (Hchar_step r j) as [Hstep _].
      destruct (Hstep Hsc) as [Hold | [Hr_eq Hj_eq]].
      * pose proof (Hupper2 (ex_intro _ r (ex_intro _ j (conj Hold Hup)))) as Hbad.
        lia.
      * subst r j. unfold upper_char_z in Hup. lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
  - destruct (PreH20 k ltac:(lia)) as [_ Hlast].
    destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq].
    + exfalso. rewrite Heq in PreH10. rewrite Hlast in PreH10. congruence.
    + lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_9_split_goal_1 : check_dict_case_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9 : check_dict_case_entail_wit_9.
Proof.
  left.
  pre_process_default.
Qed.

Lemma proof_of_check_dict_case_entail_wit_10_split_goal_1 : check_dict_case_entail_wit_10_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  unfold scan_state_z in *.
  destruct PreH14 as [Hall [Hlower [Hupper _]]].
  destruct Hlower as [Hlower1 Hlower2].
  destruct Hupper as [Hupper1 Hupper2].
  assert (Hi_last : i = Zlength (Znth k rows nil) - 1).
  {
    destruct (PreH12 k ltac:(lia)) as [Hshape Hlast].
    destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq].
    - exact Heq.
    - exfalso.
      assert (Hi_lt : i < Zlength (Znth k rows nil) - 1) by lia.
      pose proof (PreH13 k i ltac:(repeat split; lia)) as [_ Hnz].
      congruence.
  }
  assert (Hchar_equiv : forall r j,
    scanned_char_z rows (k + 1) 0 r j <-> scanned_char_z rows k i r j).
  {
    intros r j.
    unfold scanned_char_z, scanned_position_z.
    split; intro Hsc.
    - destruct Hsc as [Hr [Hpos Hj]].
      destruct Hpos as [[Hr0 Hr1] | [Hr_eq [Hj0 Hjlt]]].
      + split; [exact Hr |].
        split.
        * destruct (Z_lt_ge_dec r k) as [Hlt | Hge].
          -- left. split; [lia | exact Hr1].
          -- assert (r = k) by lia. subst r.
             right. split; [reflexivity |].
             rewrite Hi_last. lia.
        * exact Hj.
      + lia.
    - destruct Hsc as [Hr [Hpos Hj]].
      destruct Hpos as [[Hr0 Hr1] | [Hr_eq [Hj0 Hjlt]]].
      + split; [exact Hr |].
        split.
        * left. split; [lia | exact Hr1].
        * exact Hj.
      + subst r.
        split; [exact Hr |].
        split.
        * left. split; [lia | exact Hj0].
        * exact Hj.
  }
  repeat split.
  - intros r j Hsc.
    apply Hall.
    apply (proj1 (Hchar_equiv r j)).
    exact Hsc.
  - intro H.
    apply Hlower1 in H.
    destruct H as [r [j [Hsc Hc]]].
    exists r, j. split.
    + apply (proj2 (Hchar_equiv r j)). exact Hsc.
    + exact Hc.
  - intro H.
    apply Hlower2.
    destruct H as [r [j [Hsc Hc]]].
    exists r, j. split.
    + apply (proj1 (Hchar_equiv r j)). exact Hsc.
    + exact Hc.
  - intro H.
    apply Hupper1 in H.
    destruct H as [r [j [Hsc Hc]]].
    exists r, j. split.
    + apply (proj2 (Hchar_equiv r j)). exact Hsc.
    + exact Hc.
  - intro H.
    apply Hupper2.
    destruct H as [r [j [Hsc Hc]]].
    exists r, j. split.
    + apply (proj1 (Hchar_equiv r j)). exact Hsc.
    + exact Hc.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_10_split_goal_2 : check_dict_case_entail_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_10_split_goal_spatial : check_dict_case_entail_wit_10_split_goal_spatial.
Proof.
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
  cancel.
Qed.

Lemma proof_of_check_dict_case_entail_wit_10 : check_dict_case_entail_wit_10.
Proof.
  left.
  pre_process_default.
  entailer!.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth k rows nil)) (Znth k rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth k rows nil))
        (Znth k rows nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - unfold scan_state_z in *.
    destruct PreH13 as [Hall Htmp].
    destruct Htmp as [Hlower Htmp].
    destruct Htmp as [Hupper Htmp].
    destruct Hlower as [Hlower1 Hlower2].
    destruct Hupper as [Hupper1 Hupper2].
    assert (Hi_last : i = Zlength (Znth k rows nil) - 1).
    {
      destruct (PreH11 k ltac:(lia)) as [Hshape Hlast].
      destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq].
      - exact Heq.
      - exfalso.
        assert (Hi_lt : i < Zlength (Znth k rows nil) - 1) by lia.
        pose proof (PreH12 k i ltac:(repeat split; lia)) as [_ Hnz].
        congruence.
    }
    assert (Hchar_equiv : forall r j,
      scanned_char_z rows (k + 1) 0 r j <-> scanned_char_z rows k i r j).
    {
      intros r j.
      unfold scanned_char_z, scanned_position_z.
      split; intro Hsc.
      - destruct Hsc as [Hr [Hpos Hj]].
        destruct Hpos as [[Hr0 Hr1] | [Hr_eq [Hj0 Hjlt]]].
        + split; [exact Hr |].
          split.
          * destruct (Z_lt_ge_dec r k) as [Hlt | Hge].
            -- left. split; [lia | exact Hr1].
            -- assert (r = k) by lia. subst r.
               right. split; [reflexivity |].
               rewrite Hi_last. lia.
          * exact Hj.
        + lia.
      - destruct Hsc as [Hr [Hpos Hj]].
        destruct Hpos as [[Hr0 Hr1] | [Hr_eq [Hj0 Hjlt]]].
        + split; [exact Hr |].
          split.
          * left. split; [lia | exact Hr1].
          * exact Hj.
        + subst r.
          split; [exact Hr |].
          split.
          * left. split; [lia | exact Hj0].
          * exact Hj.
    }
    repeat split.
    + intros r j Hsc.
      apply Hall.
      apply (proj1 (Hchar_equiv r j)).
      exact Hsc.
    + intro H.
      apply Hlower1 in H.
      destruct H as [r [j [Hsc Hc]]].
      exists r, j. split.
      * apply (proj2 (Hchar_equiv r j)). exact Hsc.
      * exact Hc.
    + intro H.
      apply Hlower2.
      destruct H as [r [j [Hsc Hc]]].
      exists r, j. split.
      * apply (proj1 (Hchar_equiv r j)). exact Hsc.
      * exact Hc.
    + intro H.
      apply Hupper1 in H.
      destruct H as [r [j [Hsc Hc]]].
      exists r, j. split.
      * apply (proj2 (Hchar_equiv r j)). exact Hsc.
      * exact Hc.
    + intro H.
      apply Hupper2.
      destruct H as [r [j [Hsc Hc]]].
      exists r, j. split.
      * apply (proj1 (Hchar_equiv r j)). exact Hsc.
      * exact Hc.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_11_split_goal_1 : check_dict_case_entail_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_11 : check_dict_case_entail_wit_11.
Proof.
  left.
  pre_process_default.
Qed.

Lemma proof_of_check_dict_case_entail_wit_12_split_goal_1 : check_dict_case_entail_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_12_split_goal_2 : check_dict_case_entail_wit_12_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_12 : check_dict_case_entail_wit_12.
Proof. Admitted. 
