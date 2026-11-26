Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260614_09144532401_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p136_largest_smallest_integers.
Local Open Scope sac.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 :
  p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
      split; [lia |].
      split.
      * left. split; [reflexivity |].
        intros x HIn Hlt.
        inversion HIn.
      * left. split; [reflexivity |].
        intros x HIn Hgt.
        inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 :
  p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
      rewrite H in *.
      destruct H8 as [[Hi_lo Hi_hi] [Hneg Hpos]].
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl in *.
      split; [lia |].
      split.
      * destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        -- left. split; [exact Hzero |].
           intros x HIn Hxlt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn Hxlt).
           ++ subst x. lia.
           ++ contradiction.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxlt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxlt).
              ** subst x. lia.
              ** contradiction.
      * right. split; [exact H0 |].
        split.
        -- apply in_or_app. right. simpl. auto.
        -- intros x HIn Hxgt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ destruct Hpos as [[Hzero Hnone] | [Hlt _]].
              ** exfalso. apply (Hnone x HIn Hxgt).
              ** lia.
           ++ subst x. lia.
           ++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 :
  p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
      destruct H9 as [[Hi_lo Hi_hi] [Hneg Hpos]].
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl in *.
      split; [lia |].
      split.
      * destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        -- left. split; [exact Hzero |].
           intros x HIn Hxlt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn Hxlt).
           ++ subst x. lia.
           ++ contradiction.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxlt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxlt).
              ** subst x. lia.
              ** contradiction.
      * destruct Hpos as [[Hzero _] | [Hmin [Hinmin Hleast]]].
        -- exfalso. apply H0. exact Hzero.
        -- right. split; [exact H1 |].
           split.
           ++ apply in_or_app. right. simpl. auto.
           ++ intros x HIn Hxgt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** specialize (Hleast x HIn Hxgt). lia.
              ** subst x. lia.
              ** contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 :
  p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
      rewrite H0 in *.
      destruct H8 as [[Hi_lo Hi_hi] [Hneg Hpos]].
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl in *.
      split; [lia |].
      split.
      * right. split; [lia |].
        split.
        -- apply in_or_app. right. simpl. auto.
        -- intros x HIn Hxlt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ destruct Hneg as [[Hzero Hnone] | [Hlt _]].
              ** exfalso. apply (Hnone x HIn Hxlt).
              ** lia.
           ++ subst x. lia.
           ++ contradiction.
      * destruct Hpos as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        -- left. split; [exact Hzero |].
           intros x HIn Hxgt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn Hxgt).
           ++ subst x. lia.
           ++ contradiction.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxgt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxgt).
              ** subst x. lia.
              ** contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 :
  p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
      destruct H9 as [[Hi_lo Hi_hi] [Hneg Hpos]].
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl in *.
      split; [lia |].
      split.
      * destruct Hneg as [[Hzero _] | [Hlt [Hin Hbound]]].
        -- exfalso. apply H1. exact Hzero.
        -- right. split; [exact H2 |].
           split.
           ++ apply in_or_app. right. simpl. auto.
           ++ intros x HIn Hxlt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** specialize (Hbound x HIn Hxlt). lia.
              ** subst x. lia.
              ** contradiction.
      * destruct Hpos as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        -- left. split; [exact Hzero |].
           intros x HIn Hxgt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn Hxgt).
           ++ subst x. lia.
           ++ contradiction.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxgt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxgt).
              ** subst x. lia.
              ** contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 :
  p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hcur0 : Znth i input_l 0 = 0) by lia.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
      destruct H7 as [[Hi_lo Hi_hi] [Hneg Hpos]].
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl in *.
      split; [lia |].
      split.
      * destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        -- left. split; [exact Hzero |].
           intros x HIn Hxlt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn Hxlt).
           ++ subst x. rewrite Hcur0 in Hxlt. lia.
           ++ contradiction.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxlt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxlt).
              ** subst x. rewrite Hcur0 in Hxlt. lia.
              ** contradiction.
      * destruct Hpos as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        -- left. split; [exact Hzero |].
           intros x HIn Hxgt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn Hxgt).
           ++ subst x. rewrite Hcur0 in Hxgt. lia.
           ++ contradiction.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxgt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxgt).
              ** subst x. rewrite Hcur0 in Hxgt. lia.
              ** contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 :
  p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
      destruct H9 as [[Hi_lo Hi_hi] [Hneg Hpos]].
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl in *.
      split; [lia |].
      split.
      * destruct Hneg as [[Hzero _] | [Hlt [Hin Hbound]]].
        -- exfalso. apply H1. exact Hzero.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxlt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxlt).
              ** subst x. lia.
              ** contradiction.
      * destruct Hpos as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        -- left. split; [exact Hzero |].
           intros x HIn Hxgt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn Hxgt).
           ++ subst x. lia.
           ++ contradiction.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxgt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxgt).
              ** subst x. lia.
              ** contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 :
  p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
      destruct H9 as [[Hi_lo Hi_hi] [Hneg Hpos]].
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl in *.
      split; [lia |].
      split.
      * destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        -- left. split; [exact Hzero |].
           intros x HIn Hxlt.
           apply in_app_or in HIn.
           destruct HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn Hxlt).
           ++ subst x. lia.
           ++ contradiction.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxlt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxlt).
              ** subst x. lia.
              ** contradiction.
      * destruct Hpos as [[Hzero _] | [Hlt [Hin Hbound]]].
        -- exfalso. apply H0. exact Hzero.
        -- right. split; [exact Hlt |].
           split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxgt.
              apply in_app_or in HIn.
              destruct HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxgt).
              ** subst x. lia.
              ** contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_3 :
  p136_largest_smallest_integers_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H5.
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 :
  p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists (maxneg :: minpos :: nil) 2 retval_2.
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    sep_apply (IntArray.seg_single retval_2 1 minpos).
    sep_apply (IntArray.seg_single retval_2 0 maxneg).
    sep_apply (IntArray.seg_merge_to_seg retval_2 0 1 2 (maxneg :: nil) (minpos :: nil)).
    + sep_apply (IntArray.seg_to_full retval_2 0 2 (maxneg :: minpos :: nil)).
      replace (retval_2 + 0 * sizeof (INT)) with retval_2 by lia.
      change (2 - 0) with 2.
      cancel (IntArray.full lst_pre lst_size_pre input_l).
      cancel (IntArray.full retval_2 2 (maxneg :: minpos :: nil)).
    + lia.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_136_spec, largest_smallest_prefix,
        largest_negative_state, smallest_positive_state,
        neg_option_of_value, pos_option_of_value,
        is_largest_negative, is_smallest_positive in *.
      subst lst_size_pre.
      exists maxneg, minpos.
      split; [reflexivity |].
      split.
      * exact H4.
      * rewrite (sublist_self input_l (Zlength input_l)) in H4 by reflexivity.
        destruct H4 as [_ [Hneg Hpos]].
        split.
        -- destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
           ++ rewrite Hzero. simpl.
              exact Hnone.
           ++ assert (Hneq : (maxneg =? 0) = false) by (apply Z.eqb_neq; lia).
              rewrite Hneq.
              repeat split; try assumption.
        -- destruct Hpos as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
           ++ rewrite Hzero. simpl.
              exact Hnone.
           ++ assert (Hneq : (minpos =? 0) = false) by (apply Z.eqb_neq; lia).
              rewrite Hneq.
              repeat split; try assumption.
Qed.
