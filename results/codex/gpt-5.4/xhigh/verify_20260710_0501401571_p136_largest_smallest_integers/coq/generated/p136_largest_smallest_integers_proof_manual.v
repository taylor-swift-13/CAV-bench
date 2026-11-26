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
From SimpleC.EE.CAV.verify_20260710_0501401571_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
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
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
      assert (Hsub : sublist 0 0 input_l = nil) by (apply sublist_nil; lia).
      rewrite Hsub.
      split.
      * lia.
      * split.
        -- left. split.
           ++ reflexivity.
           ++ intros x HIn. inversion HIn.
        -- left. split.
           ++ reflexivity.
           ++ intros x HIn. inversion HIn.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      subst minpos.
      destruct H7 as [[Hlo Hhi] [Hneg Hpos]].
      assert (Hsplit :
        sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        reflexivity.
      }
      unfold largest_smallest_prefix.
      split.
      * lia.
      * split.
        -- rewrite Hsplit.
           unfold largest_negative_state in *.
           destruct Hneg as [[Hzero Hnoneg] | [Hlt [Hin Hbound]]].
           ++ left. split.
              ** exact Hzero.
              ** intros y Hy Hyneg.
                 apply in_app_or in Hy.
                 simpl in Hy.
                 destruct Hy as [Hy | [Hy | Hy]].
                 --- eapply Hnoneg; eauto.
                 --- subst y. lia.
                 --- contradiction.
           ++ right. split.
              ** exact Hlt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hyneg.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
        -- rewrite Hsplit.
           unfold smallest_positive_state in *.
           destruct Hpos as [[_ Hnopos] | [Hcontra _]].
           ++ right. split.
              ** exact H0.
              ** split.
                 --- apply in_or_app. right. simpl. auto.
                 --- intros y Hy Hypos.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ exfalso. eapply Hnopos; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
           ++ lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      destruct H8 as [[Hlo Hhi] [Hneg Hpos]].
      assert (Hsplit :
        sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        reflexivity.
      }
      unfold largest_smallest_prefix.
      split.
      * lia.
      * split.
        -- rewrite Hsplit.
           unfold largest_negative_state in *.
           destruct Hneg as [[Hzero Hnoneg] | [Hlt [Hin Hbound]]].
           ++ left. split.
              ** exact Hzero.
              ** intros y Hy Hyneg.
                 apply in_app_or in Hy.
                 simpl in Hy.
                 destruct Hy as [Hy | [Hy | Hy]].
                 --- eapply Hnoneg; eauto.
                 --- subst y. lia.
                 --- contradiction.
           ++ right. split.
              ** exact Hlt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hyneg.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
        -- rewrite Hsplit.
           unfold smallest_positive_state in *.
           destruct Hpos as [[Hzero _] | [Hgt [Hin Hbound]]].
           ++ lia.
           ++ right. split.
              ** exact H1.
              ** split.
                 --- apply in_or_app. right. simpl. auto.
                 --- intros y Hy Hypos.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ specialize (Hbound y Hy Hypos). lia.
                     +++ subst y. lia.
                     +++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      subst maxneg.
      destruct H7 as [[Hlo Hhi] [Hneg Hpos]].
      assert (Hsplit :
        sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        reflexivity.
      }
      unfold largest_smallest_prefix.
      split.
      * lia.
      * split.
        -- rewrite Hsplit.
           unfold largest_negative_state in *.
           destruct Hneg as [[_ Hnoneg] | [Hcontra _]].
           ++ right. split.
              ** exact H1.
              ** split.
                 --- apply in_or_app. right. simpl. auto.
                 --- intros y Hy Hyneg.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ exfalso. eapply Hnoneg; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
           ++ lia.
        -- rewrite Hsplit.
           unfold smallest_positive_state in *.
           destruct Hpos as [[Hzero Hnopos] | [Hgt [Hin Hbound]]].
           ++ left. split.
              ** exact Hzero.
              ** intros y Hy Hypos.
                 apply in_app_or in Hy.
                 simpl in Hy.
                 destruct Hy as [Hy | [Hy | Hy]].
                 --- eapply Hnopos; eauto.
                 --- subst y. lia.
                 --- contradiction.
           ++ right. split.
              ** exact Hgt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hypos.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      destruct H8 as [[Hlo Hhi] [Hneg Hpos]].
      assert (Hsplit :
        sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        reflexivity.
      }
      unfold largest_smallest_prefix.
      split.
      * lia.
      * split.
        -- rewrite Hsplit.
           unfold largest_negative_state in *.
           destruct Hneg as [[Hzero _] | [Hlt [Hin Hbound]]].
           ++ subst maxneg. contradiction.
           ++ right. split.
              ** exact H2.
              ** split.
                 --- apply in_or_app. right. simpl. auto.
                 --- intros y Hy Hyneg.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ specialize (Hbound y Hy Hyneg). lia.
                     +++ subst y. lia.
                     +++ contradiction.
        -- rewrite Hsplit.
           unfold smallest_positive_state in *.
           destruct Hpos as [[Hzero Hnopos] | [Hgt [Hin Hbound]]].
           ++ left. split.
              ** exact Hzero.
              ** intros y Hy Hypos.
                 apply in_app_or in Hy.
                 simpl in Hy.
                 destruct Hy as [Hy | [Hy | Hy]].
                 --- eapply Hnopos; eauto.
                 --- subst y. lia.
                 --- contradiction.
           ++ right. split.
              ** exact Hgt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hypos.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      destruct H6 as [[Hlo Hhi] [Hneg Hpos]].
      assert (Hsplit :
        sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        reflexivity.
      }
      unfold largest_smallest_prefix.
      split.
      * lia.
      * split.
        -- rewrite Hsplit.
           unfold largest_negative_state in *.
           destruct Hneg as [[Hzero Hnoneg] | [Hlt [Hin Hbound]]].
           ++ left. split.
              ** exact Hzero.
              ** intros y Hy Hyneg.
                 apply in_app_or in Hy.
                 simpl in Hy.
                 destruct Hy as [Hy | [Hy | Hy]].
                 --- eapply Hnoneg; eauto.
                 --- subst y. lia.
                 --- contradiction.
           ++ right. split.
              ** exact Hlt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hyneg.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
        -- rewrite Hsplit.
           unfold smallest_positive_state in *.
           destruct Hpos as [[Hzero Hnopos] | [Hgt [Hin Hbound]]].
           ++ left. split.
              ** exact Hzero.
              ** intros y Hy Hypos.
                 apply in_app_or in Hy.
                 simpl in Hy.
                 destruct Hy as [Hy | [Hy | Hy]].
                 --- eapply Hnopos; eauto.
                 --- subst y. lia.
                 --- contradiction.
           ++ right. split.
              ** exact Hgt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hypos.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      destruct H8 as [[Hlo Hhi] [Hneg Hpos]].
      assert (Hsplit :
        sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        reflexivity.
      }
      unfold largest_smallest_prefix.
      split.
      * lia.
      * split.
        -- rewrite Hsplit.
           unfold largest_negative_state in *.
           destruct Hneg as [[Hzero _] | [Hlt [Hin Hbound]]].
           ++ subst maxneg. contradiction.
           ++ right. split.
              ** exact Hlt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hyneg.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
        -- rewrite Hsplit.
           unfold smallest_positive_state in *.
           destruct Hpos as [[Hzero Hnopos] | [Hgt [Hin Hbound]]].
           ++ left. split.
              ** exact Hzero.
              ** intros y Hy Hypos.
                 apply in_app_or in Hy.
                 simpl in Hy.
                 destruct Hy as [Hy | [Hy | Hy]].
                 --- eapply Hnopos; eauto.
                 --- subst y. lia.
                 --- contradiction.
           ++ right. split.
              ** exact Hgt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hypos.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      destruct H8 as [[Hlo Hhi] [Hneg Hpos]].
      assert (Hsplit :
        sublist 0 (i + 1) input_l = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        reflexivity.
      }
      unfold largest_smallest_prefix.
      split.
      * lia.
      * split.
        -- rewrite Hsplit.
           unfold largest_negative_state in *.
           destruct Hneg as [[Hzero Hnoneg] | [Hlt [Hin Hbound]]].
           ++ left. split.
              ** exact Hzero.
              ** intros y Hy Hyneg.
                 apply in_app_or in Hy.
                 simpl in Hy.
                 destruct Hy as [Hy | [Hy | Hy]].
                 --- eapply Hnoneg; eauto.
                 --- subst y. lia.
                 --- contradiction.
           ++ right. split.
              ** exact Hlt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hyneg.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
        -- rewrite Hsplit.
           unfold smallest_positive_state in *.
           destruct Hpos as [[Hzero _] | [Hgt [Hin Hbound]]].
           ++ subst minpos. contradiction.
           ++ right. split.
              ** exact Hgt.
              ** split.
                 --- apply in_or_app. left. exact Hin.
                 --- intros y Hy Hypos.
                     apply in_app_or in Hy.
                     simpl in Hy.
                     destruct Hy as [Hy | [Hy | Hy]].
                     +++ eapply Hbound; eauto.
                     +++ subst y. lia.
                     +++ contradiction.
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists (maxneg :: minpos :: nil) 2 retval_2.
  split_pure_spatial.
  - cancel ((&( retval # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&( retval # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    change
      (((retval_2 + 1 * sizeof (INT)) # Int |-> minpos **
        (retval_2 + 0 * sizeof (INT)) # Int |-> maxneg)
       |-- ((retval_2 + 0 * sizeof (INT)) # Int |-> maxneg **
            (((retval_2 + 1 * sizeof (INT)) # Int |-> minpos) **
             (“ (2 = 2) ” && “ ((@nil Z) = (@nil Z)) ” && emp)))).
    cancel.
    split_pure_spatial.
    + cancel.
    + split_pures.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial. reflexivity.
  - repeat split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Hi : i = Zlength input_l) by lia.
      unfold problem_136_spec.
      exists maxneg, minpos.
      split.
      * reflexivity.
      * split.
        -- rewrite <- Hi. exact H6.
        -- rewrite Hi in H6.
           destruct H6 as [_ [Hneg Hpos]].
           assert (Hself : sublist 0 (Zlength input_l) input_l = input_l).
           { apply sublist_self; lia. }
           rewrite Hself in Hneg, Hpos.
           simpl.
           split.
           ++ unfold neg_option_of_value, is_largest_negative.
              destruct Hneg as [[Hzero Hnoneg] | [Hlt [Hin Hbound]]].
              ** subst maxneg. rewrite Z.eqb_refl. exact Hnoneg.
              ** destruct (Z.eqb_spec maxneg 0).
                 --- lia.
                 --- repeat split; assumption.
           ++ unfold pos_option_of_value, is_smallest_positive.
              destruct Hpos as [[Hzero Hnopos] | [Hgt [Hin Hbound]]].
              ** subst minpos. rewrite Z.eqb_refl. exact Hnopos.
              ** destruct (Z.eqb_spec minpos 0).
                 --- lia.
                 --- repeat split; assumption.
Qed.
