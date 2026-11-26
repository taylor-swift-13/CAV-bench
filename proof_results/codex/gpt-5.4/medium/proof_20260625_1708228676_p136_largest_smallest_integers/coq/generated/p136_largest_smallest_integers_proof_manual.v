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
From SimpleC.EE.CAV.proof_20260625_1708228676_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p136_largest_smallest_integers.
Local Open Scope sac.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 : p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
  simpl.
  split.
  - rewrite <- H1. lia.
  - split.
    + left. split.
      * reflexivity.
      * intros x HIn. inversion HIn.
    + left. split.
      * reflexivity.
      * intros x HIn. inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  destruct H9 as [Hrange [Hneg Hpos]].
  assert (Hsub:
    sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    f_equal.
    apply (sublist_single 0 i input_l).
    split; [lia | rewrite <- H5; lia].
  }
  unfold largest_smallest_prefix.
  split.
  - rewrite <- H5. lia.
  - split.
    + rewrite Hsub.
      destruct Hneg as [[Hmz Hnoneg] | [Hlt [Hin Hbound]]].
      * left. split.
        -- exact Hmz.
        -- intros x HIn Hxneg.
           apply in_app_or in HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnoneg x HIn). exact Hxneg.
           ++ subst x. lia.
           ++ inversion HIn.
      * right. split.
        -- exact Hlt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxneg.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxneg).
              ** subst x. lia.
              ** inversion HIn.
    + rewrite Hsub.
      destruct Hpos as [[Hm0 Hnone] | [Hgt [Hin Hbound]]].
      * right. split.
        -- exact H0.
        -- split.
           ++ apply in_or_app. right. left. reflexivity.
           ++ intros x HIn Hxpos.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** exfalso. apply (Hnone x HIn). exact Hxpos.
              ** subst x. lia.
              ** inversion HIn.
      * lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  destruct H10 as [Hrange [Hneg Hpos]].
  assert (Hsub:
    sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    f_equal.
    apply (sublist_single 0 i input_l).
    split; [lia | rewrite <- H6; lia].
  }
  unfold largest_smallest_prefix.
  split.
  - rewrite <- H6. lia.
  - split.
    + rewrite Hsub.
      destruct Hneg as [[Hm0 Hnone] | [Hlt [Hin Hbound]]].
      * left. split.
        -- exact Hm0.
        -- intros x HIn Hxneg.
           apply in_app_or in HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn). exact Hxneg.
           ++ subst x. lia.
           ++ inversion HIn.
      * right. split.
        -- exact Hlt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxneg.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxneg).
              ** subst x. lia.
              ** inversion HIn.
    + rewrite Hsub.
      destruct Hpos as [[Hm0 Hnone] | [Hgt [Hin Hbound]]].
      * lia.
      * right. split.
        -- exact H1.
        -- split.
           ++ apply in_or_app. right. left. reflexivity.
           ++ intros x HIn Hxpos.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** specialize (Hbound x HIn Hxpos). lia.
              ** subst x. lia.
              ** inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  entailer!.
  destruct H9 as [Hrange [Hneg Hpos]].
  assert (Hsub:
    sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    f_equal.
    apply (sublist_single 0 i input_l).
    split; [lia | rewrite <- H5; lia].
  }
  unfold largest_smallest_prefix.
  split.
  - rewrite <- H5. lia.
  - split.
    + rewrite Hsub.
      destruct Hneg as [[Hm0 Hnone] | [Hlt [Hin Hbound]]].
      * right. split.
        -- exact H1.
        -- split.
           ++ apply in_or_app. right. left. reflexivity.
           ++ intros x HIn Hxneg.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** exfalso. apply (Hnone x HIn). exact Hxneg.
              ** subst x. lia.
              ** inversion HIn.
      * lia.
    + rewrite Hsub.
      destruct Hpos as [[Hm0 Hnone] | [Hgt [Hin Hbound]]].
      * left. split.
        -- exact Hm0.
        -- intros x HIn Hxpos.
           apply in_app_or in HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn). exact Hxpos.
           ++ subst x. lia.
           ++ inversion HIn.
      * right. split.
        -- exact Hgt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxpos.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxpos).
              ** subst x. lia.
              ** inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  entailer!.
  destruct H10 as [Hrange [Hneg Hpos]].
  assert (Hsub:
    sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    f_equal.
    apply (sublist_single 0 i input_l).
    split; [lia | rewrite <- H6; lia].
  }
  unfold largest_smallest_prefix.
  split.
  - rewrite <- H6. lia.
  - split.
    + rewrite Hsub.
      destruct Hneg as [[Hm0 Hnone] | [Hlt [Hin Hbound]]].
      * lia.
      * right. split.
        -- exact H2.
        -- split.
           ++ apply in_or_app. right. left. reflexivity.
           ++ intros x HIn Hxneg.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** specialize (Hbound x HIn Hxneg). lia.
              ** subst x. lia.
              ** inversion HIn.
    + rewrite Hsub.
      destruct Hpos as [[Hm0 Hnone] | [Hgt [Hin Hbound]]].
      * left. split.
        -- exact Hm0.
        -- intros x HIn Hxpos.
           apply in_app_or in HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn). exact Hxpos.
           ++ subst x. lia.
           ++ inversion HIn.
      * right. split.
        -- exact Hgt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxpos.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxpos).
              ** subst x. lia.
              ** inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  entailer!.
  destruct H8 as [Hrange [Hneg Hpos]].
  assert (Hsub:
    sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    f_equal.
    apply (sublist_single 0 i input_l).
    split; [lia | rewrite <- H4; lia].
  }
  unfold largest_smallest_prefix.
  split.
  - rewrite <- H4. lia.
  - split.
    + rewrite Hsub.
      destruct Hneg as [[Hm0 Hnone] | [Hlt [Hin Hbound]]].
      * left. split.
        -- exact Hm0.
        -- intros x HIn Hxneg.
           apply in_app_or in HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn). exact Hxneg.
           ++ subst x. lia.
           ++ inversion HIn.
      * right. split.
        -- exact Hlt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxneg.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxneg).
              ** subst x. lia.
              ** inversion HIn.
    + rewrite Hsub.
      destruct Hpos as [[Hm0 Hnone] | [Hgt [Hin Hbound]]].
      * left. split.
        -- exact Hm0.
        -- intros x HIn Hxpos.
           apply in_app_or in HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn). exact Hxpos.
           ++ subst x. lia.
           ++ inversion HIn.
      * right. split.
        -- exact Hgt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxpos.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxpos).
              ** subst x. lia.
              ** inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  entailer!.
  destruct H10 as [Hrange [Hneg Hpos]].
  assert (Hsub:
    sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    f_equal.
    apply (sublist_single 0 i input_l).
    split; [lia | rewrite <- H6; lia].
  }
  unfold largest_smallest_prefix.
  split.
  - rewrite <- H6. lia.
  - split.
    + rewrite Hsub.
      destruct Hneg as [[Hm0 Hnone] | [Hlt [Hin Hbound]]].
      * lia.
      * right. split.
        -- exact Hlt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxneg.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxneg).
              ** subst x. lia.
              ** inversion HIn.
    + rewrite Hsub.
      destruct Hpos as [[Hm0 Hnone] | [Hgt [Hin Hbound]]].
      * left. split.
        -- exact Hm0.
        -- intros x HIn Hxpos.
           apply in_app_or in HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn). exact Hxpos.
           ++ subst x. lia.
           ++ inversion HIn.
      * right. split.
        -- exact Hgt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxpos.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxpos).
              ** subst x. lia.
              ** inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  entailer!.
  destruct H10 as [Hrange [Hneg Hpos]].
  assert (Hsub:
    sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    f_equal.
    apply (sublist_single 0 i input_l).
    split; [lia | rewrite <- H6; lia].
  }
  unfold largest_smallest_prefix.
  split.
  - rewrite <- H6. lia.
  - split.
    + rewrite Hsub.
      destruct Hneg as [[Hm0 Hnone] | [Hlt [Hin Hbound]]].
      * left. split.
        -- exact Hm0.
        -- intros x HIn Hxneg.
           apply in_app_or in HIn as [HIn | [Hx | HIn]].
           ++ apply (Hnone x HIn). exact Hxneg.
           ++ subst x. lia.
           ++ inversion HIn.
      * right. split.
        -- exact Hlt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxneg.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxneg).
              ** subst x. lia.
              ** inversion HIn.
    + rewrite Hsub.
      destruct Hpos as [[Hm0 Hnone] | [Hgt [Hin Hbound]]].
      * lia.
      * right. split.
        -- exact Hgt.
        -- split.
           ++ apply in_or_app. left. exact Hin.
           ++ intros x HIn Hxpos.
              apply in_app_or in HIn as [HIn | [Hx | HIn]].
              ** apply (Hbound x HIn Hxpos).
              ** subst x. lia.
              ** inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists (maxneg :: minpos :: nil).
  Exists 2.
  Exists retval_2.
  entailer!.
  - rewrite (IntArray.full_unfold retval_2 2 (minpos :: nil) maxneg).
    cancel ((retval_2 + 0 * sizeof ( INT )) # Int |-> maxneg).
    sep_apply_r_atomic (IntArray.seg_single retval_2 1 minpos).
    cancel ((retval_2 + 1 * sizeof ( INT )) # Int |-> minpos).
  - assert (Hi : i = Zlength input_l) by lia.
    subst i.
    unfold problem_136_spec.
    exists maxneg, minpos.
    split; [reflexivity |].
    split; [exact H8 |].
    simpl.
    destruct H8 as [_ [Hneg Hpos]].
    rewrite sublist_self in Hneg, Hpos by lia.
    split.
    + destruct Hneg as [[Hm0 Hnone] | [Hlt [Hin Hbound]]].
      * subst maxneg. exact Hnone.
      * unfold neg_option_of_value.
        destruct (maxneg =? 0) eqn:Heq.
        -- apply Z.eqb_eq in Heq. lia.
        -- repeat split; assumption.
    + destruct Hpos as [[Hm0 Hnone] | [Hgt [Hin Hbound]]].
      * subst minpos. exact Hnone.
      * unfold pos_option_of_value.
        destruct (minpos =? 0) eqn:Heq.
        -- apply Z.eqb_eq in Heq. lia.
        -- repeat split; assumption.
Qed.
