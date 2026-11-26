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
From SimpleC.EE.CAV.proof_20260630_00332915654_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.proof_20260630_00332915654_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope sac.

Lemma proof_of_total_match_safety_wit_6_split_goal_1 : total_match_safety_wit_6_split_goal_1.
Proof.
  unfold total_match_safety_wit_6_split_goal_1.
  intros.
  entailer!.
  assert (Hrows_total_nonneg : forall rows, 0 <= rows_total_len_z_74 rows).
  {
    induction rows as [|row rows IH]; simpl.
    - lia.
    - unfold row_len_z_74, string_length in *.
      pose proof (Zlength_nonneg (row_payload_z_74 row)).
      lia.
  }
  assert (Hprefix_le_total : forall rows k,
    0 <= k <= Zlength rows ->
    total_prefix_len_z_74 rows k <= rows_total_len_z_74 rows).
  {
    induction rows as [|row rows IH]; intros k Hk.
    - unfold total_prefix_len_z_74. simpl. lia.
    - destruct (Z_le_gt_dec k 0).
      + assert (k = 0) by lia. subst k.
        unfold total_prefix_len_z_74. simpl. lia.
      + assert (1 <= k) by lia.
        unfold total_prefix_len_z_74 in *.
        replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia.
        simpl.
        rewrite Zlength_cons in Hk.
        specialize (IH (k - 1)).
        assert (0 <= k - 1 <= Zlength rows) by lia.
        specialize (IH H).
        lia.
  }
  assert (Hstep : total_prefix_state_74 rows1 (i + 1) (num1 + retval)).
  {
    unfold total_prefix_state_74, total_prefix_len_z_74 in *.
    destruct PreH11 as [[Hilo HiZ] Hprefix].
    assert (Hirows : i < Zlength rows1) by lia.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) rows1 =
      firstn (Z.to_nat i) rows1 ++ [Znth i rows1 nil]).
    {
      rewrite (firstn_skipSn (@nil Z) (Z.to_nat i) rows1) at 1.
      2:{ rewrite Zlength_correct in Hirows; lia. }
      rewrite firstn_app.
      assert (length (firstn (Z.to_nat i) rows1) = Z.to_nat i) by
        (rewrite length_firstn, Zlength_correct; lia).
      rewrite firstn_all2 by lia.
      replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) rows1))%nat with 1%nat by lia.
      rewrite skipn_app.
      replace (Z.to_nat i - length (firstn (Z.to_nat i) rows1))%nat with 0%nat by lia.
      rewrite skipn_all2 by lia.
      simpl.
      reflexivity.
    }
    split.
    - lia.
    - rewrite Hfirstn, Hprefix. simpl. rewrite PreH1. lia.
  }
  destruct Hstep as [Hrange Hstep].
  rewrite Hstep.
  eapply Z.le_trans; [apply Hprefix_le_total; exact Hrange|exact PreH16].
Qed.

Lemma proof_of_total_match_safety_wit_6_split_goal_2 : total_match_safety_wit_6_split_goal_2.
Proof.
  unfold total_match_safety_wit_6_split_goal_2.
  intros.
  entailer!.
  assert (Hrows_total_nonneg : forall rows, 0 <= rows_total_len_z_74 rows).
  {
    induction rows as [|row rows IH]; simpl.
    - lia.
    - unfold row_len_z_74, string_length in *.
      pose proof (Zlength_nonneg (row_payload_z_74 row)).
      lia.
  }
  assert (Hstep : total_prefix_state_74 rows1 (i + 1) (num1 + retval)).
  {
    unfold total_prefix_state_74, total_prefix_len_z_74 in *.
    destruct PreH11 as [[Hilo HiZ] Hprefix].
    assert (Hirows : i < Zlength rows1) by lia.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) rows1 =
      firstn (Z.to_nat i) rows1 ++ [Znth i rows1 nil]).
    {
      rewrite (firstn_skipSn (@nil Z) (Z.to_nat i) rows1) at 1.
      2:{ rewrite Zlength_correct in Hirows; lia. }
      rewrite firstn_app.
      assert (length (firstn (Z.to_nat i) rows1) = Z.to_nat i) by
        (rewrite length_firstn, Zlength_correct; lia).
      rewrite firstn_all2 by lia.
      replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) rows1))%nat with 1%nat by lia.
      rewrite skipn_app.
      replace (Z.to_nat i - length (firstn (Z.to_nat i) rows1))%nat with 0%nat by lia.
      rewrite skipn_all2 by lia.
      simpl.
      reflexivity.
    }
    split.
    - lia.
    - rewrite Hfirstn, Hprefix. simpl. rewrite PreH1. lia.
  }
  destruct Hstep as [_ Hstep].
  rewrite Hstep.
  apply Hrows_total_nonneg.
Qed.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  unfold total_match_safety_wit_6.
  left.
  intros.
  split.
  - apply proof_of_total_match_safety_wit_6_split_goal_1; auto.
  - apply proof_of_total_match_safety_wit_6_split_goal_2; auto.
Qed.

Lemma proof_of_total_match_safety_wit_9_split_goal_1 : total_match_safety_wit_9_split_goal_1.
Proof.
  unfold total_match_safety_wit_9_split_goal_1.
  intros.
  entailer!.
  assert (Hrows_total_nonneg : forall rows, 0 <= rows_total_len_z_74 rows).
  {
    induction rows as [|row rows IH]; simpl.
    - lia.
    - unfold row_len_z_74, string_length in *.
      pose proof (Zlength_nonneg (row_payload_z_74 row)).
      lia.
  }
  assert (Hprefix_le_total : forall rows k,
    0 <= k <= Zlength rows ->
    total_prefix_len_z_74 rows k <= rows_total_len_z_74 rows).
  {
    induction rows as [|row rows IH]; intros k Hk.
    - unfold total_prefix_len_z_74. simpl. lia.
    - destruct (Z_le_gt_dec k 0).
      + assert (k = 0) by lia. subst k.
        unfold total_prefix_len_z_74. simpl. lia.
      + assert (1 <= k) by lia.
        unfold total_prefix_len_z_74 in *.
        replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia.
        simpl.
        rewrite Zlength_cons in Hk.
        specialize (IH (k - 1)).
        assert (0 <= k - 1 <= Zlength rows) by lia.
        specialize (IH H).
        lia.
  }
  assert (Hstep : total_prefix_state_74 rows2 (i + 1) (num2 + retval)).
  {
    unfold total_prefix_state_74, total_prefix_len_z_74 in *.
    destruct PreH11 as [[Hilo HiZ] Hprefix].
    assert (Hirows : i < Zlength rows2) by lia.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) rows2 =
      firstn (Z.to_nat i) rows2 ++ [Znth i rows2 nil]).
    {
      rewrite (firstn_skipSn (@nil Z) (Z.to_nat i) rows2) at 1.
      2:{ rewrite Zlength_correct in Hirows; lia. }
      rewrite firstn_app.
      assert (length (firstn (Z.to_nat i) rows2) = Z.to_nat i) by
        (rewrite length_firstn, Zlength_correct; lia).
      rewrite firstn_all2 by lia.
      replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) rows2))%nat with 1%nat by lia.
      rewrite skipn_app.
      replace (Z.to_nat i - length (firstn (Z.to_nat i) rows2))%nat with 0%nat by lia.
      rewrite skipn_all2 by lia.
      simpl.
      reflexivity.
    }
    split.
    - lia.
    - rewrite Hfirstn, Hprefix. simpl. rewrite PreH1. lia.
  }
  destruct Hstep as [Hrange Hstep].
  rewrite Hstep.
  eapply Z.le_trans; [apply Hprefix_le_total; exact Hrange|exact PreH18].
Qed.

Lemma proof_of_total_match_safety_wit_9_split_goal_2 : total_match_safety_wit_9_split_goal_2.
Proof.
  unfold total_match_safety_wit_9_split_goal_2.
  intros.
  entailer!.
  assert (Hrows_total_nonneg : forall rows, 0 <= rows_total_len_z_74 rows).
  {
    induction rows as [|row rows IH]; simpl.
    - lia.
    - unfold row_len_z_74, string_length in *.
      pose proof (Zlength_nonneg (row_payload_z_74 row)).
      lia.
  }
  assert (Hstep : total_prefix_state_74 rows2 (i + 1) (num2 + retval)).
  {
    unfold total_prefix_state_74, total_prefix_len_z_74 in *.
    destruct PreH11 as [[Hilo HiZ] Hprefix].
    assert (Hirows : i < Zlength rows2) by lia.
    assert (Hfirstn :
      firstn (Z.to_nat (i + 1)) rows2 =
      firstn (Z.to_nat i) rows2 ++ [Znth i rows2 nil]).
    {
      rewrite (firstn_skipSn (@nil Z) (Z.to_nat i) rows2) at 1.
      2:{ rewrite Zlength_correct in Hirows; lia. }
      rewrite firstn_app.
      assert (length (firstn (Z.to_nat i) rows2) = Z.to_nat i) by
        (rewrite length_firstn, Zlength_correct; lia).
      rewrite firstn_all2 by lia.
      replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) rows2))%nat with 1%nat by lia.
      rewrite skipn_app.
      replace (Z.to_nat i - length (firstn (Z.to_nat i) rows2))%nat with 0%nat by lia.
      rewrite skipn_all2 by lia.
      simpl.
      reflexivity.
    }
    split.
    - lia.
    - rewrite Hfirstn, Hprefix. simpl. rewrite PreH1. lia.
  }
  destruct Hstep as [_ Hstep].
  rewrite Hstep.
  apply Hrows_total_nonneg.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  unfold total_match_safety_wit_9.
  left.
  intros.
  split.
  - apply proof_of_total_match_safety_wit_9_split_goal_1; auto.
  - apply proof_of_total_match_safety_wit_9_split_goal_2; auto.
Qed.

Lemma proof_of_total_match_entail_wit_1_split_goal_1 : total_match_entail_wit_1_split_goal_1.
Proof.
  pre_process_default.
  unfold rows_well_formed_74 in PreH6.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_1_split_goal_2 : total_match_entail_wit_1_split_goal_2.
Proof.
  pre_process_default.
  unfold rows_well_formed_74 in PreH6.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_1_split_goal_3 : total_match_entail_wit_1_split_goal_3.
Proof.
  pre_process_default.
  unfold rows_well_formed_74 in PreH5.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_1_split_goal_4 : total_match_entail_wit_1_split_goal_4.
Proof.
  pre_process_default.
  unfold rows_well_formed_74 in PreH5.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_1_split_goal_5 : total_match_entail_wit_1_split_goal_5.
Proof.
  pre_process_default.
  unfold total_prefix_state_74, total_prefix_len_z_74.
  unfold rows_well_formed_74 in PreH5.
  destruct PreH5 as [Hzrows _].
  split; simpl; lia.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  right.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + apply proof_of_total_match_entail_wit_1_split_goal_1; auto.
    + apply proof_of_total_match_entail_wit_1_split_goal_2; auto.
    + apply proof_of_total_match_entail_wit_1_split_goal_3; auto.
    + apply proof_of_total_match_entail_wit_1_split_goal_4; auto.
    + apply proof_of_total_match_entail_wit_1_split_goal_5; auto.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_1 : total_match_entail_wit_2_split_goal_1.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst1_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [Hrow _].
  rewrite Hrow.
  apply c_string_Zlength.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_2 : total_match_entail_wit_2_split_goal_2.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst1_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [_ [_ Hlen]].
  exact Hlen.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_3 : total_match_entail_wit_2_split_goal_3.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst1_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [_ [Hvalid _]].
  exact Hvalid.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_spatial : total_match_entail_wit_2_split_goal_spatial.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst1_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [Hrow _].
  rewrite Hrow.
  rewrite c_string_Zlength.
  cancel (CharArray.full row_ptr_2
    (string_length (row_payload_z_74 (Znth i rows1 nil)) + 1)
    (c_string (row_payload_z_74 (Znth i rows1 nil)))).
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  right.
  pre_process_default.
  split_pure_spatial.
  - apply proof_of_total_match_entail_wit_2_split_goal_spatial; auto.
  - split_pures.
    + apply proof_of_total_match_entail_wit_2_split_goal_1; auto.
    + apply proof_of_total_match_entail_wit_2_split_goal_2; auto.
    + apply proof_of_total_match_entail_wit_2_split_goal_3; auto.
Qed.

Lemma proof_of_total_match_entail_wit_3_split_goal_1 : total_match_entail_wit_3_split_goal_1.
Proof.
  pre_process_default.
  unfold total_prefix_state_74, total_prefix_len_z_74 in *.
  destruct PreH11 as [[Hilo HiZ] Hprefix].
  unfold rows_well_formed_74 in PreH8.
  destruct PreH8 as [Hzrows _].
  assert (Hirows : i < Zlength rows1) by lia.
  assert (Hfirstn :
    firstn (Z.to_nat (i + 1)) rows1 =
    firstn (Z.to_nat i) rows1 ++ [Znth i rows1 nil]).
  {
    rewrite Zlength_correct in Hirows.
    rewrite (firstn_skipSn (@nil Z) (Z.to_nat i) rows1) at 1; try lia.
    rewrite firstn_app.
    assert (length (firstn (Z.to_nat i) rows1) = Z.to_nat i) by
      (rewrite length_firstn, Zlength_correct; lia).
    rewrite firstn_all2 by lia.
    replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) rows1))%nat with 1%nat by lia.
    rewrite skipn_app.
    replace (Z.to_nat i - length (firstn (Z.to_nat i) rows1))%nat with 0%nat by lia.
    rewrite skipn_all2 by lia.
    simpl.
    reflexivity.
  }
  split.
  - lia.
  - rewrite Hfirstn.
    rewrite Hprefix.
    simpl.
    rewrite PreH1.
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_3_split_goal_2 : total_match_entail_wit_3_split_goal_2.
Proof.
  pre_process_default.
  rewrite PreH1.
  apply string_length_nonneg.
Qed.

Lemma proof_of_total_match_entail_wit_3_split_goal_spatial : total_match_entail_wit_3_split_goal_spatial.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst1_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [Hrow _].
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst1_pre i lst1_size_pre row_ptr rows1 (Znth i rows1 nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) in Hmerge.
  rewrite Hrow in Hmerge.
  rewrite PreH14 in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  right.
  pre_process_default.
  split_pure_spatial.
  - apply proof_of_total_match_entail_wit_3_split_goal_spatial; auto.
  - split_pures.
    + apply proof_of_total_match_entail_wit_3_split_goal_1; auto.
    + apply proof_of_total_match_entail_wit_3_split_goal_2; auto.
Qed.

Lemma proof_of_total_match_entail_wit_5_split_goal_1 : total_match_entail_wit_5_split_goal_1.
Proof.
  pre_process_default.
  unfold total_prefix_state_74, total_prefix_len_z_74.
  rewrite PreH4.
  split; simpl; lia.
Qed.

Lemma proof_of_total_match_entail_wit_5_split_goal_2 : total_match_entail_wit_5_split_goal_2.
Proof.
  pre_process_default.
  unfold total_prefix_state_74, total_prefix_len_z_74 in PreH10.
  destruct PreH10 as [_ Hprefix].
  unfold rows_well_formed_74 in PreH7.
  destruct PreH7 as [Hzrows _].
  assert (Hirows : i = Zlength rows1) by lia.
  rewrite Hirows in Hprefix.
  rewrite Zlength_correct in Hprefix.
  rewrite Z2Nat.id in Hprefix by lia.
  rewrite firstn_all in Hprefix.
  exact Hprefix.
Qed.

Lemma proof_of_total_match_entail_wit_5_split_goal_3 : total_match_entail_wit_5_split_goal_3.
Proof.
  pre_process_default.
  unfold rows_well_formed_74 in PreH8.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  right.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + apply proof_of_total_match_entail_wit_5_split_goal_1; auto.
    + apply proof_of_total_match_entail_wit_5_split_goal_2; auto.
    + apply proof_of_total_match_entail_wit_5_split_goal_3; auto.
Qed.

Lemma proof_of_total_match_entail_wit_6_split_goal_1 : total_match_entail_wit_6_split_goal_1.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst2_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [Hrow _].
  rewrite Hrow.
  apply c_string_Zlength.
Qed.

Lemma proof_of_total_match_entail_wit_6_split_goal_2 : total_match_entail_wit_6_split_goal_2.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst2_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [_ [_ Hlen]].
  exact Hlen.
Qed.

Lemma proof_of_total_match_entail_wit_6_split_goal_3 : total_match_entail_wit_6_split_goal_3.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst2_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [_ [Hvalid _]].
  exact Hvalid.
Qed.

Lemma proof_of_total_match_entail_wit_6_split_goal_spatial : total_match_entail_wit_6_split_goal_spatial.
Proof.
  pre_process_default.
  pose proof PreH8 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst2_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [Hrow _].
  rewrite Hrow.
  rewrite c_string_Zlength.
  cancel (CharArray.full row_ptr_2
    (string_length (row_payload_z_74 (Znth i rows2 nil)) + 1)
    (c_string (row_payload_z_74 (Znth i rows2 nil)))).
Qed.

Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof.
  right.
  pre_process_default.
  split_pure_spatial.
  - apply proof_of_total_match_entail_wit_6_split_goal_spatial; auto.
  - split_pures.
    + apply proof_of_total_match_entail_wit_6_split_goal_1; auto.
    + apply proof_of_total_match_entail_wit_6_split_goal_2; auto.
    + apply proof_of_total_match_entail_wit_6_split_goal_3; auto.
Qed.

Lemma proof_of_total_match_entail_wit_7_split_goal_1 : total_match_entail_wit_7_split_goal_1.
Proof.
  pre_process_default.
  unfold total_prefix_state_74, total_prefix_len_z_74 in *.
  destruct PreH11 as [[Hilo HiZ] Hprefix].
  unfold rows_well_formed_74 in PreH9.
  destruct PreH9 as [Hzrows _].
  assert (Hirows : i < Zlength rows2) by lia.
  assert (Hfirstn :
    firstn (Z.to_nat (i + 1)) rows2 =
    firstn (Z.to_nat i) rows2 ++ [Znth i rows2 nil]).
  {
    rewrite Zlength_correct in Hirows.
    rewrite (firstn_skipSn (@nil Z) (Z.to_nat i) rows2) at 1; try lia.
    rewrite firstn_app.
    assert (length (firstn (Z.to_nat i) rows2) = Z.to_nat i) by
      (rewrite length_firstn, Zlength_correct; lia).
    rewrite firstn_all2 by lia.
    replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) rows2))%nat with 1%nat by lia.
    rewrite skipn_app.
    replace (Z.to_nat i - length (firstn (Z.to_nat i) rows2))%nat with 0%nat by lia.
    rewrite skipn_all2 by lia.
    simpl.
    reflexivity.
  }
  split.
  - lia.
  - rewrite Hfirstn.
    rewrite Hprefix.
    simpl.
    rewrite PreH1.
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_7_split_goal_2 : total_match_entail_wit_7_split_goal_2.
Proof.
  pre_process_default.
  rewrite PreH1.
  apply string_length_nonneg.
Qed.

Lemma proof_of_total_match_entail_wit_7_split_goal_spatial : total_match_entail_wit_7_split_goal_spatial.
Proof.
  pre_process_default.
  pose proof PreH9 as Hwf.
  unfold rows_well_formed_74 in Hwf.
  destruct Hwf as [_ [_ [_ Hrow]]].
  specialize (Hrow i).
  assert (0 <= i < lst2_size_pre) by lia.
  specialize (Hrow H).
  destruct Hrow as [Hrow _].
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst2_pre i lst2_size_pre row_ptr rows2 (Znth i rows2 nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) in Hmerge.
  rewrite Hrow in Hmerge.
  rewrite PreH14 in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  right.
  pre_process_default.
  split_pure_spatial.
  - apply proof_of_total_match_entail_wit_7_split_goal_spatial; auto.
  - split_pures.
    + apply proof_of_total_match_entail_wit_7_split_goal_1; auto.
    + apply proof_of_total_match_entail_wit_7_split_goal_2; auto.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  pre_process_default.
  assert (Hrows_total_nonneg : forall rows, 0 <= rows_total_len_z_74 rows).
  {
    induction rows as [|row rows IH]; simpl.
    - lia.
    - unfold row_len_z_74, string_length.
      lia.
  }
  assert (Hstring_of_list_len : forall l, String.length (string_of_list_z_74 l) = length l).
  {
    induction l as [|x xs IH]; simpl; auto.
  }
  assert (Hrow_string_len : forall row,
    String.length (row_string_z_74 row) = Z.to_nat (row_len_z_74 row)).
  {
    intros row.
    unfold row_string_z_74, row_len_z_74, string_length.
    rewrite Hstring_of_list_len.
    rewrite Zlength_correct.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hsum_nat_acc : forall rows acc,
    fold_left (fun acc s => acc + String.length s) (rows_to_strings_z_74 rows) acc =
    acc + Z.to_nat (rows_total_len_z_74 rows)).
  {
    intros rows.
    induction rows as [|row rows IH]; intros acc; simpl.
    - reflexivity.
    - rewrite IH.
      rewrite Hrow_string_len.
      rewrite Z2Nat.inj_add by
        (try apply string_length_nonneg; apply Hrows_total_nonneg).
      lia.
  }
  assert (Hnum2 : num2 = rows_total_len_z_74 rows2).
  {
    unfold total_prefix_state_74, total_prefix_len_z_74 in PreH12.
    destruct PreH12 as [_ Hprefix].
    unfold rows_well_formed_74 in PreH10.
    destruct PreH10 as [Hzrows _].
    assert (Hirows : i = Zlength rows2) by lia.
    rewrite Hirows in Hprefix.
    rewrite Zlength_correct in Hprefix.
    rewrite Z2Nat.id in Hprefix by lia.
    rewrite firstn_all in Hprefix.
    exact Hprefix.
  }
  Left.
  Exists lst1_pre, rows1, lst1_size_pre.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + exact PreH2.
    + unfold rows_well_formed_74 in PreH9; lia.
    + unfold problem_74_spec_z, problem_74_spec.
      left.
      split.
      * rewrite (Hsum_nat_acc rows1 0), (Hsum_nat_acc rows2 0).
        simpl.
        rewrite PreH6, Hnum2.
        apply Z2Nat.inj_le; lia.
      * reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  pre_process_default.
  assert (Hrows_total_nonneg : forall rows, 0 <= rows_total_len_z_74 rows).
  {
    induction rows as [|row rows IH]; simpl.
    - lia.
    - unfold row_len_z_74, string_length.
      lia.
  }
  assert (Hstring_of_list_len : forall l, String.length (string_of_list_z_74 l) = length l).
  {
    induction l as [|x xs IH]; simpl; auto.
  }
  assert (Hrow_string_len : forall row,
    String.length (row_string_z_74 row) = Z.to_nat (row_len_z_74 row)).
  {
    intros row.
    unfold row_string_z_74, row_len_z_74, string_length.
    rewrite Hstring_of_list_len.
    rewrite Zlength_correct.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hsum_nat_acc : forall rows acc,
    fold_left (fun acc s => acc + String.length s) (rows_to_strings_z_74 rows) acc =
    acc + Z.to_nat (rows_total_len_z_74 rows)).
  {
    intros rows.
    induction rows as [|row rows IH]; intros acc; simpl.
    - reflexivity.
    - rewrite IH.
      rewrite Hrow_string_len.
      rewrite Z2Nat.inj_add by
        (try apply string_length_nonneg; apply Hrows_total_nonneg).
      lia.
  }
  assert (Hnum2 : num2 = rows_total_len_z_74 rows2).
  {
    unfold total_prefix_state_74, total_prefix_len_z_74 in PreH12.
    destruct PreH12 as [_ Hprefix].
    unfold rows_well_formed_74 in PreH10.
    destruct PreH10 as [Hzrows _].
    assert (Hirows : i = Zlength rows2) by lia.
    rewrite Hirows in Hprefix.
    rewrite Zlength_correct in Hprefix.
    rewrite Z2Nat.id in Hprefix by lia.
    rewrite firstn_all in Hprefix.
    exact Hprefix.
  }
  Right.
  Exists lst2_pre, rows2, lst2_size_pre.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + exact PreH2.
    + unfold rows_well_formed_74 in PreH10; lia.
    + unfold problem_74_spec_z, problem_74_spec.
      right.
      split.
      * rewrite (Hsum_nat_acc rows1 0), (Hsum_nat_acc rows2 0).
        simpl.
        rewrite PreH6, Hnum2.
        apply Z2Nat.inj_lt; lia.
      * reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
Qed.
