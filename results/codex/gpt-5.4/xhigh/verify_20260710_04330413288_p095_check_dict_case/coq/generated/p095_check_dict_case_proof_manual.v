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
From SimpleC.EE.CAV.verify_20260710_04330413288_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260710_04330413288_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

Lemma proof_of_check_dict_case_safety_wit_36 : check_dict_case_safety_wit_36.
Proof.
  left.
  pre_process_default.
  entailer!.
  unfold rows_well_formed_z in PreH18.
  destruct PreH18 as [_ Hrows].
  pose proof (Hrows k ltac:(lia)) as Hrow.
  destruct Hrow as [[Hlen Hbound] _].
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_37 : check_dict_case_safety_wit_37.
Proof.
  left.
  pre_process_default.
  entailer!.
  unfold rows_well_formed_z in PreH16.
  destruct PreH16 as [_ Hrows].
  pose proof (Hrows k ltac:(lia)) as Hrow.
  destruct Hrow as [[Hlen Hbound] _].
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof.
  right.
  pre_process_default.
  unfold problem_95_spec_z, problem_95_spec, rows_to_dictionary_z, bool_of_z.
  unfold rows_well_formed_z in PreH4.
  destruct PreH4 as [Hlen _].
  destruct rows as [| row rows']; simpl in *.
  - entailer!.
  - rewrite PreH1 in Hlen.
    apply Zlength_nil_inv in Hlen.
    discriminate.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z, scanned_has_upper_z.
  unfold scanned_char_z, scanned_position_z.
  repeat split.
  - intros r j Hscan.
    destruct Hscan as [_ [Hpos _]].
    destruct Hpos as [[Hlt _] | [_ Hi]]; lia.
  - intros Hlower; lia.
  - intros Hlower.
    destruct Hlower as [r [j [Hscan _]]].
    destruct Hscan as [_ [Hpos _]].
    destruct Hpos as [[Hlt _] | [_ Hi]]; lia.
  - intros Hupper; lia.
  - intros Hupper.
    destruct Hupper as [r [j [Hscan _]]].
    destruct Hscan as [_ [Hpos _]].
    destruct Hpos as [[Hlt _] | [_ Hi]]; lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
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
    entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5 : check_dict_case_entail_wit_5.
Proof.
  right.
  pre_process_default.
  unfold rows_well_formed_z in PreH6.
  destruct PreH6 as [_ Hrows].
  pose proof (Hrows k ltac:(lia)) as Hrow.
  destruct Hrow as [[Hlen _] _].
  entailer!; lia.
Qed.

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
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
  intros m0 Hm.
  left.
  simpl.
  repeat split; auto.
Qed.

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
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
  intros m0 Hm.
  left.
  simpl.
  repeat split; auto.
Qed.

Lemma proof_of_check_dict_case_entail_wit_8_1 : check_dict_case_entail_wit_8_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  - unfold rows_well_formed_z in PreH18.
    destruct PreH18 as [Hrows_len Hrows].
    pose proof (Hrows k ltac:(lia)) as Hrow.
    destruct Hrow as [[Hlen Hbound] [Hlast Hascii]].
    assert (i <> Zlength (Znth k rows nil) - 1).
    {
      intro Hi_eq.
      replace (Zlength (Znth k rows nil) - 1) with i in Hlast by lia.
      apply PreH10 in Hlast.
      contradiction.
    }
    lia.
  - unfold rows_well_formed_z in PreH18.
    destruct PreH18 as [Hrows_len Hrows].
    pose proof (Hrows k ltac:(lia)) as Hrow.
    destruct Hrow as [[Hlen Hbound] [Hlast Hascii]].
    assert (Hpayload : payload_index_z (Znth k rows nil) i).
    {
      unfold payload_index_z.
      split; [lia|].
      assert (Hi_ne_last : i <> Zlength (Znth k rows nil) - 1).
      {
        intro Hi_eq.
        replace (Zlength (Znth k rows nil) - 1) with i in Hlast by lia.
        apply PreH10 in Hlast.
        contradiction.
      }
      lia.
    }
    assert (Hchar_lower : lower_char_z (Znth i (Znth k rows nil) 0)).
    {
      unfold lower_char_z.
      lia.
    }
    assert (Hchar_not_upper : ~ upper_char_z (Znth i (Znth k rows nil) 0)).
    {
      unfold upper_char_z.
      lia.
    }
    assert (Hisupper_ne1 : isupper <> 1).
    {
      intro Hisupper1.
      apply PreH1.
      lia.
    }
    assert (Hisupper0 : isupper = 0) by lia.
    unfold scan_state_z in PreH20.
    destruct PreH20 as [Hall [Hlower [Hupper [Hislower [Hisupper Hsum]]]]].
    split.
    + intros r j Hscan.
      destruct Hscan as [Hr [Hpos Hj]].
      destruct Hpos as [[Hr_lt Hjnonneg] | [Hr_eq Hjrange]].
      * apply Hall.
        repeat split; try lia.
        left; split; lia.
      * assert (j < i \/ j = i) by lia.
        subst r.
        destruct H as [Hj_lt | Hj_eq].
        -- apply Hall.
           repeat split; try lia.
           right; split; lia.
        -- subst j.
           exact (or_intror Hchar_lower).
    + split.
      * split.
        -- intros _.
           exists k, i.
           split.
           ++ split.
              ** rewrite Hrows_len. lia.
              ** split.
                 --- right; split; lia.
                 --- unfold payload_index_z in Hpayload; lia.
           ++ exact Hchar_lower.
        -- intros _.
           lia.
      * split.
        -- split.
           ++ intros Hisupper1.
              apply (proj1 Hupper) in Hisupper1.
              destruct Hisupper1 as [r [j [Hscan Hupper_char]]].
              exists r, j.
              split.
              ** destruct Hscan as [Hr [Hpos Hj]].
                 split.
                 --- rewrite Hrows_len in Hr.
                     lia.
                 --- split.
                     +++ destruct Hpos as [[Hr_lt Hjnonneg] | [Hr_eq Hjrange]].
                         *** left; split; lia.
                         *** subst r. right; split; lia.
                     +++ exact Hj.
              ** exact Hupper_char.
           ++ intros Hupper_new.
              destruct Hupper_new as [r [j [Hscan Hupper_char]]].
              destruct Hscan as [Hr [Hpos Hj]].
              destruct Hpos as [[Hr_lt Hjnonneg] | [Hr_eq Hjrange]].
              ** apply (proj2 Hupper).
                 exists r, j.
                 split.
                 --- repeat split; try lia.
                     left; split; lia.
                 --- exact Hupper_char.
              ** assert (j < i \/ j = i) by lia.
                 subst r.
                 destruct H as [Hj_lt | Hj_eq].
                 --- apply (proj2 Hupper).
                     exists k, j.
                     split.
                     +++ repeat split; try lia.
                         right; split; lia.
                     +++ exact Hupper_char.
                 --- subst j.
                     exfalso.
                     apply Hchar_not_upper.
                     exact Hupper_char.
        -- split.
           ++ lia.
           ++ split.
              ** exact Hisupper.
              ** rewrite Hisupper0.
                 lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_8_2 : check_dict_case_entail_wit_8_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  - unfold rows_well_formed_z in PreH16.
    destruct PreH16 as [Hrows_len Hrows].
    pose proof (Hrows k ltac:(lia)) as Hrow.
    destruct Hrow as [[Hlen Hbound] [Hlast Hascii]].
    assert (i <> Zlength (Znth k rows nil) - 1).
    {
      intro Hi_eq.
      replace (Zlength (Znth k rows nil) - 1) with i in Hlast by lia.
      apply PreH8 in Hlast.
      contradiction.
    }
    lia.
  - unfold rows_well_formed_z in PreH16.
    destruct PreH16 as [Hrows_len Hrows].
    pose proof (Hrows k ltac:(lia)) as Hrow.
    destruct Hrow as [[Hlen Hbound] [Hlast Hascii]].
    assert (Hpayload : payload_index_z (Znth k rows nil) i).
    {
      unfold payload_index_z.
      split; [lia|].
      assert (Hi_ne_last : i <> Zlength (Znth k rows nil) - 1).
      {
        intro Hi_eq.
        replace (Zlength (Znth k rows nil) - 1) with i in Hlast by lia.
        apply PreH8 in Hlast.
        contradiction.
      }
      lia.
    }
    assert (Hchar_upper : upper_char_z (Znth i (Znth k rows nil) 0)).
    {
      unfold upper_char_z.
      lia.
    }
    assert (Hchar_not_lower : ~ lower_char_z (Znth i (Znth k rows nil) 0)).
    {
      unfold lower_char_z.
      lia.
    }
    assert (Hislower_ne1 : islower <> 1).
    {
      intro Hislower1.
      apply PreH1.
      lia.
    }
    assert (Hislower0 : islower = 0) by lia.
    unfold scan_state_z in PreH18.
    destruct PreH18 as [Hall [Hlower [Hupper [Hislower [Hisupper Hsum]]]]].
    split.
    + intros r j Hscan.
      destruct Hscan as [Hr [Hpos Hj]].
      destruct Hpos as [[Hr_lt Hjnonneg] | [Hr_eq Hjrange]].
      * apply Hall.
        repeat split; try lia.
        left; split; lia.
      * assert (j < i \/ j = i) by lia.
        subst r.
        destruct H as [Hj_lt | Hj_eq].
        -- apply Hall.
           repeat split; try lia.
           right; split; lia.
        -- subst j.
           exact (or_introl Hchar_upper).
    + split.
      * split.
        -- intros Hislower1.
           apply (proj1 Hlower) in Hislower1.
           destruct Hislower1 as [r [j [Hscan Hlower_char]]].
           exists r, j.
           split.
           ++ destruct Hscan as [Hr [Hpos Hj]].
              split.
              ** rewrite Hrows_len in Hr.
                 lia.
              ** split.
                 --- destruct Hpos as [[Hr_lt Hjnonneg] | [Hr_eq Hjrange]].
                     +++ left; split; lia.
                     +++ subst r. right; split; lia.
                 --- exact Hj.
           ++ exact Hlower_char.
        -- intros Hlower_new.
           destruct Hlower_new as [r [j [Hscan Hlower_char]]].
           destruct Hscan as [Hr [Hpos Hj]].
           destruct Hpos as [[Hr_lt Hjnonneg] | [Hr_eq Hjrange]].
           ++ apply (proj2 Hlower).
              exists r, j.
              split.
              ** repeat split; try lia.
                 left; split; lia.
              ** exact Hlower_char.
           ++ assert (j < i \/ j = i) by lia.
              subst r.
              destruct H as [Hj_lt | Hj_eq].
              ** apply (proj2 Hlower).
                 exists k, j.
                 split.
                 --- repeat split; try lia.
                     right; split; lia.
                 --- exact Hlower_char.
              ** subst j.
                 exfalso.
                 apply Hchar_not_lower.
                 exact Hlower_char.
      * split.
        -- split.
           ++ intros _.
              exists k, i.
              split.
              ** split.
                 --- rewrite Hrows_len. lia.
                 --- split.
                     +++ right; split; lia.
                     +++ unfold payload_index_z in Hpayload; lia.
              ** exact Hchar_upper.
           ++ intros _.
              lia.
        -- split.
           ++ exact Hislower.
           ++ split.
              ** lia.
              ** rewrite Hislower0.
                 lia.
Qed.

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
  entailer!.
Qed.
