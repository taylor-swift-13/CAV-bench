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
From SimpleC.EE.CAV.verify_20260618_13211124272_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  subst na.
  subst nb.
  Left.
  Exists l (@nil Z).
  sep_apply CharArray.full_to_seg.
  rewrite (CharArray.seg_empty retval 0 0).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  subst na.
  subst nb.
  Right.
  Exists l (@nil Z).
  sep_apply CharArray.full_to_seg.
  rewrite (CharArray.seg_empty retval 0 0).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof.
  pre_process.
  replace (i - i) with 0 by lia.
  prop_apply (CharArray.seg_length output i (na + 1) (replace_Znth 0 48 rest_l_2)).
  Intros.
  Left.
  Exists (sublist 1 (na + 1 - i) (replace_Znth 0 48 rest_l_2))
         (out_l_2 ++ sublist 0 1 (replace_Znth 0 48 rest_l_2)).
  sep_apply_l_atomic (CharArray.seg_split_to_seg output i (i + 1) (na + 1) (replace_Znth 0 48 rest_l_2)).
  - entailer!.
  - replace (i + 1 - i) with 1 by lia.
    sep_apply_l_atomic (CharArray.seg_merge_to_seg output 0 i (i + 1) out_l_2 (sublist 0 1 (replace_Znth 0 48 rest_l_2))).
    + entailer!.
    + split_pure_spatial.
      * cancel (CharArray.seg output 0 (i + 1) (out_l_2 ++ sublist 0 1 (replace_Znth 0 48 rest_l_2))).
        cancel (CharArray.seg output (i + 1) (na + 1) (sublist 1 (na + 1 - i) (replace_Znth 0 48 rest_l_2))).
        cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
        cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
        cancel (((&("n"))) # Int |-> na).
      * assert (Htail_len : 1 <= Zlength rest_l_2).
        {
          rewrite <- Zlength_correct in H20.
          rewrite Zlength_replace_Znth in H20.
          lia.
        }
        assert (Hsub : sublist 0 1 (replace_Znth 0 48 rest_l_2) = 48 :: nil).
        {
          change 1 with (0 + 1).
          rewrite (sublist_single 0 0 (replace_Znth 0 48 rest_l_2)).
          - rewrite Znth_replace_Znth_Same; [reflexivity | lia].
          - rewrite Zlength_replace_Znth; lia.
        }
        rewrite Hsub.
        split_pures; dump_pre_spatial; try rewrite Zlength_app; try rewrite Zlength_cons; try rewrite Zlength_nil; try lia; auto.
        -- intros k Hk.
           destruct (Z_lt_dec k i).
           { rewrite app_Znth1 by lia.
             apply H18; lia.
           }
           { assert (k = i) by lia; subst k.
             rewrite app_Znth2 by lia.
             rewrite H15.
             replace (i - i) with 0 by lia.
             change (48 <> 0); lia.
           }
        -- intros k Hk.
           destruct (Z_lt_dec k i).
           { rewrite app_Znth1 by lia.
             apply H19; lia.
           }
           { assert (k = i) by lia; subst k.
             left.
             split.
             { rewrite app_Znth1 in H by (rewrite H13; lia).
               rewrite app_Znth1 in H by (rewrite H14; lia).
               exact H.
             }
             rewrite app_Znth2 by lia.
             rewrite H15.
             replace (i - i) with 0 by lia.
             change (48 = 48); reflexivity.
           }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof.
  pre_process.
  replace (i - i) with 0 by lia.
  prop_apply (CharArray.seg_length output i (nb + 1) (replace_Znth 0 48 rest_l_2)).
  Intros.
  Right.
  Exists (sublist 1 (nb + 1 - i) (replace_Znth 0 48 rest_l_2))
         (out_l_2 ++ sublist 0 1 (replace_Znth 0 48 rest_l_2)).
  sep_apply_l_atomic (CharArray.seg_split_to_seg output i (i + 1) (nb + 1) (replace_Znth 0 48 rest_l_2)).
  - entailer!.
  - replace (i + 1 - i) with 1 by lia.
    sep_apply_l_atomic (CharArray.seg_merge_to_seg output 0 i (i + 1) out_l_2 (sublist 0 1 (replace_Znth 0 48 rest_l_2))).
    + entailer!.
    + split_pure_spatial.
      * cancel (CharArray.seg output 0 (i + 1) (out_l_2 ++ sublist 0 1 (replace_Znth 0 48 rest_l_2))).
        cancel (CharArray.seg output (i + 1) (nb + 1) (sublist 1 (nb + 1 - i) (replace_Znth 0 48 rest_l_2))).
        cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
        cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
        cancel (((&("n"))) # Int |-> nb).
      * assert (Htail_len : 1 <= Zlength rest_l_2).
        {
          rewrite <- Zlength_correct in H20.
          rewrite Zlength_replace_Znth in H20.
          lia.
        }
        assert (Hsub : sublist 0 1 (replace_Znth 0 48 rest_l_2) = 48 :: nil).
        {
          change 1 with (0 + 1).
          rewrite (sublist_single 0 0 (replace_Znth 0 48 rest_l_2)).
          - rewrite Znth_replace_Znth_Same; [reflexivity | lia].
          - rewrite Zlength_replace_Znth; lia.
        }
        rewrite Hsub.
        split_pures; dump_pre_spatial; try rewrite Zlength_app; try rewrite Zlength_cons; try rewrite Zlength_nil; try lia; auto.
        -- intros k Hk.
           destruct (Z_lt_dec k i).
           { rewrite app_Znth1 by lia.
             apply H18; lia.
           }
           { assert (k = i) by lia; subst k.
             rewrite app_Znth2 by lia.
             rewrite H15.
             replace (i - i) with 0 by lia.
             change (48 <> 0); lia.
           }
        -- intros k Hk.
           destruct (Z_lt_dec k i).
           { rewrite app_Znth1 by lia.
             apply H19; lia.
           }
           { assert (k = i) by lia; subst k.
             left.
             split.
             { rewrite app_Znth1 in H by (rewrite H13; lia).
               rewrite app_Znth1 in H by (rewrite H14; lia).
               exact H.
             }
             rewrite app_Znth2 by lia.
             rewrite H15.
             replace (i - i) with 0 by lia.
             change (48 = 48); reflexivity.
           }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Proof.
  pre_process.
  replace (i - i) with 0 by lia.
  prop_apply (CharArray.seg_length output i (na + 1) (replace_Znth 0 49 rest_l_2)).
  Intros.
  Left.
  Exists (sublist 1 (na + 1 - i) (replace_Znth 0 49 rest_l_2))
         (out_l_2 ++ sublist 0 1 (replace_Znth 0 49 rest_l_2)).
  sep_apply_l_atomic (CharArray.seg_split_to_seg output i (i + 1) (na + 1) (replace_Znth 0 49 rest_l_2)).
  - entailer!.
  - replace (i + 1 - i) with 1 by lia.
    sep_apply_l_atomic (CharArray.seg_merge_to_seg output 0 i (i + 1) out_l_2 (sublist 0 1 (replace_Znth 0 49 rest_l_2))).
    + entailer!.
    + split_pure_spatial.
      * cancel (CharArray.seg output 0 (i + 1) (out_l_2 ++ sublist 0 1 (replace_Znth 0 49 rest_l_2))).
        cancel (CharArray.seg output (i + 1) (na + 1) (sublist 1 (na + 1 - i) (replace_Znth 0 49 rest_l_2))).
        cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
        cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
        cancel (((&("n"))) # Int |-> na).
      * assert (Htail_len : 1 <= Zlength rest_l_2).
        {
          rewrite <- Zlength_correct in H20.
          rewrite Zlength_replace_Znth in H20.
          lia.
        }
        assert (Hsub : sublist 0 1 (replace_Znth 0 49 rest_l_2) = 49 :: nil).
        {
          change 1 with (0 + 1).
          rewrite (sublist_single 0 0 (replace_Znth 0 49 rest_l_2)).
          - rewrite Znth_replace_Znth_Same; [reflexivity | lia].
          - rewrite Zlength_replace_Znth; lia.
        }
        rewrite Hsub.
        split_pures; dump_pre_spatial; try rewrite Zlength_app; try rewrite Zlength_cons; try rewrite Zlength_nil; try lia; auto.
        -- intros k Hk.
           destruct (Z_lt_dec k i).
           { rewrite app_Znth1 by lia.
             apply H18; lia.
           }
           { assert (k = i) by lia; subst k.
             rewrite app_Znth2 by lia.
             rewrite H15.
             replace (i - i) with 0 by lia.
             change (49 <> 0); lia.
           }
        -- intros k Hk.
           destruct (Z_lt_dec k i).
           { rewrite app_Znth1 by lia.
             apply H19; lia.
           }
           { assert (k = i) by lia; subst k.
             right.
             split.
             { rewrite app_Znth1 in H by (rewrite H13; lia).
               rewrite app_Znth1 in H by (rewrite H14; lia).
               exact H.
             }
             rewrite app_Znth2 by lia.
             rewrite H15.
             replace (i - i) with 0 by lia.
             change (49 = 49); reflexivity.
           }
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Proof.
  pre_process.
  replace (i - i) with 0 by lia.
  prop_apply (CharArray.seg_length output i (nb + 1) (replace_Znth 0 49 rest_l_2)).
  Intros.
  Right.
  Exists (sublist 1 (nb + 1 - i) (replace_Znth 0 49 rest_l_2))
         (out_l_2 ++ sublist 0 1 (replace_Znth 0 49 rest_l_2)).
  sep_apply_l_atomic (CharArray.seg_split_to_seg output i (i + 1) (nb + 1) (replace_Znth 0 49 rest_l_2)).
  - entailer!.
  - replace (i + 1 - i) with 1 by lia.
    sep_apply_l_atomic (CharArray.seg_merge_to_seg output 0 i (i + 1) out_l_2 (sublist 0 1 (replace_Znth 0 49 rest_l_2))).
    + entailer!.
    + split_pure_spatial.
      * cancel (CharArray.seg output 0 (i + 1) (out_l_2 ++ sublist 0 1 (replace_Znth 0 49 rest_l_2))).
        cancel (CharArray.seg output (i + 1) (nb + 1) (sublist 1 (nb + 1 - i) (replace_Znth 0 49 rest_l_2))).
        cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
        cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
        cancel (((&("n"))) # Int |-> nb).
      * assert (Htail_len : 1 <= Zlength rest_l_2).
        {
          rewrite <- Zlength_correct in H20.
          rewrite Zlength_replace_Znth in H20.
          lia.
        }
        assert (Hsub : sublist 0 1 (replace_Znth 0 49 rest_l_2) = 49 :: nil).
        {
          change 1 with (0 + 1).
          rewrite (sublist_single 0 0 (replace_Znth 0 49 rest_l_2)).
          - rewrite Znth_replace_Znth_Same; [reflexivity | lia].
          - rewrite Zlength_replace_Znth; lia.
        }
        rewrite Hsub.
        split_pures; dump_pre_spatial; try rewrite Zlength_app; try rewrite Zlength_cons; try rewrite Zlength_nil; try lia; auto.
        -- intros k Hk.
           destruct (Z_lt_dec k i).
           { rewrite app_Znth1 by lia.
             apply H18; lia.
           }
           { assert (k = i) by lia; subst k.
             rewrite app_Znth2 by lia.
             rewrite H15.
             replace (i - i) with 0 by lia.
             change (49 <> 0); lia.
           }
        -- intros k Hk.
           destruct (Z_lt_dec k i).
           { rewrite app_Znth1 by lia.
             apply H19; lia.
           }
           { assert (k = i) by lia; subst k.
             right.
             split.
             { rewrite app_Znth1 in H by (rewrite H13; lia).
               rewrite app_Znth1 in H by (rewrite H14; lia).
               exact H.
             }
             rewrite app_Znth2 by lia.
             rewrite H15.
             replace (i - i) with 0 by lia.
             change (49 = 49); reflexivity.
           }
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = nb) by lia.
  rewrite Hi in *.
  clear Hi.
  replace (nb - nb) with 0 by lia.
  prop_apply (CharArray.seg_length output nb (nb + 1) (replace_Znth 0 0 rest_l)).
  Intros.
  assert (Htail_len : Zlength rest_l = 1).
  {
    match goal with
    | Hlen : Z.of_nat (Datatypes.length (replace_Znth 0 0 rest_l)) = nb + 1 - nb |- _ =>
        rewrite <- Zlength_correct in Hlen;
        rewrite Zlength_replace_Znth in Hlen;
        lia
    end.
  }
  assert (Htail : replace_Znth 0 0 rest_l = 0 :: nil).
  {
    destruct rest_l as [| x xs].
    - rewrite Zlength_nil in Htail_len; lia.
    - destruct xs as [| y ys].
      + reflexivity.
      + rewrite !Zlength_cons in Htail_len.
        pose proof (Zlength_nonneg ys).
        lia.
  }
  rewrite Htail.
  sep_apply_l_atomic (CharArray.seg_merge_to_full output 0 nb (nb + 1) out_l_2 (0 :: nil)).
  - entailer!.
  - replace (output + 0 * sizeof(CHAR)) with output in * by lia.
    destruct (Z_lt_dec nb na) as [Hlt | Hnlt].
    + Left.
      Exists out_l_2 nb.
      split_pure_spatial.
      * replace (output + 0 * sizeof(CHAR)) with output by lia.
        replace (nb + 1 - 0) with (nb + 1) by lia.
        cancel (CharArray.full output (nb + 1) (out_l_2 ++ 0 :: nil)).
        cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
        cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
      * split_pures; dump_pre_spatial; try lia; auto;
        try (intros k Hk; apply H17; lia);
        try (intros k Hk; apply H18; lia).
    + Right.
      assert (Heq : na = nb) by lia.
      Exists out_l_2 na.
      rewrite Heq.
      split_pure_spatial.
      * replace (output + 0 * sizeof(CHAR)) with output by lia.
        replace (nb + 1 - 0) with (nb + 1) by lia.
        cancel (CharArray.full output (nb + 1) (out_l_2 ++ 0 :: nil)).
        cancel (CharArray.full a_pre (nb + 1) (l1 ++ 0 :: nil)).
        cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
      * split_pures; dump_pre_spatial; try lia; auto;
        try (intros k Hk; apply H15; lia);
        try (intros k Hk; apply H17; lia);
        try (intros k Hk; apply H18; lia).
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = na) by lia.
  rewrite Hi in *.
  clear Hi.
  replace (na - na) with 0 by lia.
  prop_apply (CharArray.seg_length output na (na + 1) (replace_Znth 0 0 rest_l)).
  Intros.
  assert (Htail_len : Zlength rest_l = 1).
  {
    match goal with
    | Hlen : Z.of_nat (Datatypes.length (replace_Znth 0 0 rest_l)) = na + 1 - na |- _ =>
        rewrite <- Zlength_correct in Hlen;
        rewrite Zlength_replace_Znth in Hlen;
        lia
    end.
  }
  assert (Htail : replace_Znth 0 0 rest_l = 0 :: nil).
  {
    destruct rest_l as [| x xs].
    - rewrite Zlength_nil in Htail_len; lia.
    - destruct xs as [| y ys].
      + reflexivity.
      + rewrite !Zlength_cons in Htail_len.
        pose proof (Zlength_nonneg ys).
        lia.
  }
  rewrite Htail.
  sep_apply_l_atomic (CharArray.seg_merge_to_full output 0 na (na + 1) out_l_2 (0 :: nil)).
  - entailer!.
  - replace (output + 0 * sizeof(CHAR)) with output in * by lia.
    Right.
    Exists out_l_2 na.
    split_pure_spatial.
    + replace (output + 0 * sizeof(CHAR)) with output by lia.
      replace (na + 1 - 0) with (na + 1) by lia.
      cancel (CharArray.full output (na + 1) (out_l_2 ++ 0 :: nil)).
      cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
      cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    + split_pures; dump_pre_spatial; try lia; auto;
      try (intros k Hk; apply H15; lia);
      try (intros k Hk; apply H17; lia);
      try (intros k Hk; apply H18; lia).
Qed.
