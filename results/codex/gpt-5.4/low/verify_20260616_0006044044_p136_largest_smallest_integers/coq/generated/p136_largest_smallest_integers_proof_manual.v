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
From SimpleC.EE.CAV.verify_20260616_0006044044_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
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
  Exists (sublist 0 0 input_l).
  Exists (sublist 0 (Zlength input_l) input_l).
  entailer!.
  - rewrite sublist_nil. reflexivity.
  - rewrite sublist_length; lia.
  - lia.
  - lia.
  - unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
    split; [lia|].
    split.
    + left. split.
      * reflexivity.
      * intros x HIn. rewrite sublist_nil in HIn. contradiction.
    + left. split.
      * reflexivity.
      * intros x HIn. rewrite sublist_nil in HIn. contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 :
  p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  unfold largest_smallest_prefix in H9.
  destruct H9 as [_ [Hneg Hpos]].
  Exists (sublist 0 (i + 1) input_l).
  Exists (sublist (i + 1) (Zlength input_l) input_l).
  entailer!.
  - rewrite <- (sublist_split 0 (i + 1) input_l) by lia. reflexivity.
  - rewrite sublist_length; lia.
  - lia.
  - lia.
  - unfold largest_smallest_prefix.
    split; [lia|].
    split.
    + exact Hneg.
    + unfold smallest_positive_state in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      right. split; [lia|].
      split.
      * right. simpl. auto.
      * intros y Hy Hypos.
         destruct Hpos as [[Hmz0 Hnone] | [Hgt [Hin Hbound]]].
         -- apply in_app_or in Hy.
            destruct Hy as [Hy | [Hy | Hy]].
            ++ exfalso. eapply Hnone; eauto.
            ++ subst y. lia.
            ++ contradiction.
         -- apply in_app_or in Hy.
            destruct Hy as [Hy | [Hy | Hy]].
            ++ lia.
            ++ subst y. lia.
            ++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 :
  p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  unfold largest_smallest_prefix in H10.
  destruct H10 as [_ [Hneg Hpos]].
  Exists (sublist 0 (i + 1) input_l).
  Exists (sublist (i + 1) (Zlength input_l) input_l).
  entailer!.
  - rewrite <- (sublist_split 0 (i + 1) input_l) by lia. reflexivity.
  - rewrite sublist_length; lia.
  - lia.
  - lia.
  - unfold largest_smallest_prefix.
    split; [lia|].
    split.
    + exact Hneg.
    + unfold smallest_positive_state in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      right. split; [lia|].
      split.
      * right. simpl. auto.
      * intros y Hy Hypos.
         apply in_app_or in Hy.
         destruct Hy as [Hy | [Hy | Hy]].
         ++ destruct Hpos as [[Hmz0 Hnone] | [Hgt [Hin Hbound]]].
            ** exfalso. eapply Hnone; eauto.
            ** eapply Z.le_trans; [lia|eapply Hbound; eauto].
         ++ subst y. lia.
         ++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 :
  p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  unfold largest_smallest_prefix in H9.
  destruct H9 as [_ [Hneg Hpos]].
  Exists (sublist 0 (i + 1) input_l).
  Exists (sublist (i + 1) (Zlength input_l) input_l).
  entailer!.
  - rewrite <- (sublist_split 0 (i + 1) input_l) by lia. reflexivity.
  - rewrite sublist_length; lia.
  - lia.
  - lia.
  - unfold largest_smallest_prefix.
    split; [lia|].
    split.
    * unfold largest_negative_state in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      right. split; [lia|].
      split.
      -- right. simpl. auto.
      -- intros y Hy Hyneg.
         apply in_app_or in Hy.
         destruct Hy as [Hy | [Hy | Hy]].
         ++ destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
            ** exfalso. eapply Hnone; eauto.
            ** lia.
         ++ subst y. lia.
         ++ contradiction.
    * exact Hpos.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 :
  p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  unfold largest_smallest_prefix in H10.
  destruct H10 as [_ [Hneg Hpos]].
  Exists (sublist 0 (i + 1) input_l).
  Exists (sublist (i + 1) (Zlength input_l) input_l).
  entailer!.
  - rewrite <- (sublist_split 0 (i + 1) input_l) by lia. reflexivity.
  - rewrite sublist_length; lia.
  - lia.
  - lia.
  - unfold largest_smallest_prefix.
    split; [lia|].
    split.
    * unfold largest_negative_state in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      right. split; [lia|].
      split.
      -- right. simpl. auto.
      -- intros y Hy Hyneg.
         apply in_app_or in Hy.
         destruct Hy as [Hy | [Hy | Hy]].
         ++ destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
            ** exfalso. eapply Hnone; eauto.
            ** eapply Z.le_trans; [eapply Hbound; eauto|lia].
         ++ subst y. lia.
         ++ contradiction.
    * exact Hpos.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 :
  p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  unfold largest_smallest_prefix in H8.
  destruct H8 as [_ [Hneg Hpos]].
  Exists (sublist 0 (i + 1) input_l).
  Exists (sublist (i + 1) (Zlength input_l) input_l).
  entailer!.
  - rewrite <- (sublist_split 0 (i + 1) input_l) by lia. reflexivity.
  - rewrite sublist_length; lia.
  - lia.
  - lia.
  - unfold largest_smallest_prefix.
    split; [lia|].
    split.
    * unfold largest_negative_state in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
      -- left. split; [exact Hzero|].
         intros y Hy Hyneg.
         apply in_app_or in Hy.
         destruct Hy as [Hy | [Hy | Hy]].
         ++ eauto.
         ++ subst y. lia.
         ++ contradiction.
      -- right. split; [exact Hlt|].
         split.
         ++ apply in_or_app. left. exact Hin.
         ++ intros y Hy Hyneg.
            apply in_app_or in Hy.
            destruct Hy as [Hy | [Hy | Hy]].
            ** eauto.
            ** subst y. lia.
            ** contradiction.
    * unfold smallest_positive_state in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      destruct Hpos as [[Hzero Hnone] | [Hgt [Hin Hbound]]].
      -- left. split; [exact Hzero|].
         intros y Hy Hypos.
         apply in_app_or in Hy.
         destruct Hy as [Hy | [Hy | Hy]].
         ++ eauto.
         ++ subst y. lia.
         ++ contradiction.
      -- right. split; [exact Hgt|].
         split.
         ++ apply in_or_app. left. exact Hin.
         ++ intros y Hy Hypos.
            apply in_app_or in Hy.
            destruct Hy as [Hy | [Hy | Hy]].
            ** eauto.
            ** subst y. lia.
            ** contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 :
  p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  unfold largest_smallest_prefix in H10.
  destruct H10 as [_ [Hneg Hpos]].
  Exists (sublist 0 (i + 1) input_l).
  Exists (sublist (i + 1) (Zlength input_l) input_l).
  entailer!.
  - rewrite <- (sublist_split 0 (i + 1) input_l) by lia. reflexivity.
  - rewrite sublist_length; lia.
  - lia.
  - lia.
  - unfold largest_smallest_prefix.
    split; [lia|].
    split.
    * unfold largest_negative_state in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
      -- contradiction.
      -- right. split; [exact Hlt|].
         split.
         ++ apply in_or_app. left. exact Hin.
         ++ intros y Hy Hyneg.
            apply in_app_or in Hy.
            destruct Hy as [Hy | [Hy | Hy]].
            ** eauto.
            ** subst y. lia.
            ** contradiction.
    * exact Hpos.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 :
  p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  unfold largest_smallest_prefix in H10.
  destruct H10 as [_ [Hneg Hpos]].
  Exists (sublist 0 (i + 1) input_l).
  Exists (sublist (i + 1) (Zlength input_l) input_l).
  entailer!.
  - rewrite <- (sublist_split 0 (i + 1) input_l) by lia. reflexivity.
  - rewrite sublist_length; lia.
  - lia.
  - lia.
  - unfold largest_smallest_prefix.
    split; [lia|].
    split.
    * exact Hneg.
    * unfold smallest_positive_state in *.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      simpl.
      destruct Hpos as [[Hzero Hnone] | [Hgt [Hin Hbound]]].
      -- contradiction.
      -- right. split; [exact Hgt|].
         split.
         ++ apply in_or_app. left. exact Hin.
         ++ intros y Hy Hypos.
            apply in_app_or in Hy.
            destruct Hy as [Hy | [Hy | Hy]].
            ** eauto.
            ** subst y. lia.
            ** contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 :
  p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists (maxneg :: minpos :: nil).
  Exists 2.
  Exists retval_2.
  entailer!.
  - unfold problem_136_spec.
    exists maxneg, minpos.
    split; [reflexivity|].
    split.
    + rewrite <- H4. exact H9.
    + unfold neg_option_of_value, pos_option_of_value.
      destruct (Z.eqb_spec maxneg 0), (Z.eqb_spec minpos 0); subst; simpl; tauto.
Qed.
