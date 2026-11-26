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
From SimpleC.EE.CAV.verify_20260626_1036031682_p068_pluck Require Import p068_pluck_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p068_pluck.
Local Open Scope sac.

Lemma proof_of_p068_pluck_entail_wit_1 : p068_pluck_entail_wit_1.
Proof.
  pre_process.
  Right.
  Exists nil 0.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 2).
  split_pure_spatial.
  - cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption;
      try reflexivity;
      try (unfold problem_68_pre; exact I).
    unfold problem_68_spec, list_nonnegative, pluck_best_spec.
    rewrite Zsublist_nil by lia.
    simpl.
    split.
    + intros j [Hj0 Hj1].
      rewrite Zlength_correct in Hj1.
      simpl in Hj1.
      lia.
    + intros x [].
Qed.

Lemma proof_of_p068_pluck_return_wit_1 : p068_pluck_return_wit_1.
Proof.
  pre_process.
  subst output_size_2.
  assert (Hi_eq : i = Zlength input_l) by lia.
  assert (Hreturn_spec : problem_68_spec input_l output_l_2).
  {
    rewrite <- (sublist_self input_l i) by exact Hi_eq.
    exact H13.
  }
  Right.
  Exists data_2 output_l_2 2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.seg data_2 0 2 output_l_2).
    cancel (IntArray.undef_seg data_2 2 2).
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption;
      try reflexivity;
      try (unfold problem_68_pre; exact I);
      try exact Hreturn_spec.
Qed.

Lemma proof_of_p068_pluck_return_wit_2 : p068_pluck_return_wit_2.
Proof.
  pre_process.
  subst output_size_2.
  subst output_l_2.
  assert (Hi_eq : i = Zlength input_l) by lia.
  assert (Hreturn_spec : problem_68_spec input_l nil).
  {
    rewrite <- (sublist_self input_l i) by exact Hi_eq.
    exact H13.
  }
  Left.
  Exists data_2 nil 0.
  rewrite (IntArray.seg_empty data_2 0 0).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.undef_seg data_2 0 2).
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption;
      try reflexivity;
      try (unfold problem_68_pre; exact I);
      try exact Hreturn_spec.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_5 : p068_pluck_entail_wit_2_5.
Proof.
  pre_process.
  subst output_size_2.
  destruct output_l_2 as [| old_value [| old_index rest]].
  - rewrite Zlength_correct in H15. simpl in H15. lia.
  - rewrite Zlength_correct in H15. simpl in H15. lia.
  - destruct rest as [| extra rest].
    + replace (0 - 0) with 0 in H by lia.
      rewrite Znth0_cons in H.
      assert (Hprefix_split :
                sublist 0 (i + 1) input_l =
                  sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      assert (Hnew_spec :
                problem_68_spec (sublist 0 (i + 1) input_l)
                  (old_value :: old_index :: nil)).
      {
        unfold problem_68_spec in *.
        destruct H16 as [_ Hbest_old].
        simpl in Hbest_old.
        destruct Hbest_old as
          [old_idx [Hidx_eq [Hnth [Heven_old [Hmin_old Hfirst_old]]]]].
        assert (Hold_idx_lt : (old_idx < length (sublist 0 i input_l))%nat).
        {
          apply nth_error_Some.
          rewrite Hnth.
          discriminate.
        }
        split.
        - unfold list_nonnegative.
          intros j Hj.
          assert (Hj_bound : 0 <= j < i + 1).
          {
            rewrite Zlength_sublist0 in Hj by lia.
            exact Hj.
          }
          rewrite Znth_sublist0 by lia.
          apply H7.
          lia.
        - rewrite Hprefix_split.
          simpl.
          exists old_idx.
          split.
          + exact Hidx_eq.
          + split.
            * rewrite nth_error_app1 by exact Hold_idx_lt.
              exact Hnth.
            * split.
              -- exact Heven_old.
              -- split.
                 ++ intros x Hin Heven.
                    apply in_app_or in Hin.
                    destruct Hin as [Hin | [Hx | []]].
                    ** apply Hmin_old; assumption.
                    ** subst x. lia.
                 ++ intros j Hj.
                    rewrite app_nth1 by lia.
                    apply Hfirst_old.
                    exact Hj.
      }
      Left. Left. Left.
      Exists (old_value :: old_index :: nil) 2.
      rewrite IntArray.undef_seg_empty.
      split_pure_spatial.
      * cancel (IntArray.full arr_pre arr_size_pre input_l).
        cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
        cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
        cancel (IntArray.seg data 0 2 (old_value :: old_index :: nil)).
      * split_pures;
          dump_pre_spatial;
          try lia;
          try assumption;
          try reflexivity;
          try (unfold problem_68_pre; exact I);
          try exact Hnew_spec.
    + rewrite Zlength_correct in H15. simpl in H15. lia.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_3 : p068_pluck_entail_wit_2_3.
Proof.
  pre_process.
  subst output_size_2.
  destruct output_l_2 as [| old_value [| old_index rest]].
  - rewrite Zlength_correct in H13. simpl in H13. lia.
  - rewrite Zlength_correct in H13. simpl in H13. lia.
  - destruct rest as [| extra rest].
    + assert (Hprefix_split :
                sublist 0 (i + 1) input_l =
                  sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      assert (Hnew_spec :
                problem_68_spec (sublist 0 (i + 1) input_l)
                  (old_value :: old_index :: nil)).
      {
        unfold problem_68_spec in *.
        destruct H14 as [_ Hbest_old].
        simpl in Hbest_old.
        destruct Hbest_old as
          [old_idx [Hidx_eq [Hnth [Heven_old [Hmin_old Hfirst_old]]]]].
        assert (Hold_idx_lt : (old_idx < length (sublist 0 i input_l))%nat).
        {
          apply nth_error_Some.
          rewrite Hnth.
          discriminate.
        }
        split.
        - unfold list_nonnegative.
          intros j Hj.
          assert (Hj_bound : 0 <= j < i + 1).
          {
            rewrite Zlength_sublist0 in Hj by lia.
            exact Hj.
          }
          rewrite Znth_sublist0 by lia.
          apply H5.
          lia.
        - rewrite Hprefix_split.
          simpl.
          exists old_idx.
          split.
          + exact Hidx_eq.
          + split.
            * rewrite nth_error_app1 by exact Hold_idx_lt.
              exact Hnth.
            * split.
              -- exact Heven_old.
              -- split.
                 ++ intros x Hin Heven.
                    apply in_app_or in Hin.
                    destruct Hin as [Hin | [Hx | []]].
                    ** apply Hmin_old; assumption.
                    ** subst x. contradiction.
                 ++ intros j Hj.
                    rewrite app_nth1 by lia.
                    apply Hfirst_old.
                    exact Hj.
      }
      Left. Left. Left.
      Exists (old_value :: old_index :: nil) 2.
      rewrite IntArray.undef_seg_empty.
      split_pure_spatial.
      * cancel (IntArray.full arr_pre arr_size_pre input_l).
        cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
        cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
        cancel (IntArray.seg data 0 2 (old_value :: old_index :: nil)).
      * split_pures;
          dump_pre_spatial;
          try lia;
          try assumption;
          try reflexivity;
          try (unfold problem_68_pre; exact I);
          try exact Hnew_spec.
    + rewrite Zlength_correct in H13. simpl in H13. lia.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_4 : p068_pluck_entail_wit_2_4.
Proof.
  pre_process.
  subst output_size_2.
  subst output_l_2.
  assert (Hprefix_split :
            sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    reflexivity.
  }
  assert (Hnew_spec :
            problem_68_spec (sublist 0 (i + 1) input_l) nil).
  {
    unfold problem_68_spec in *.
    destruct H14 as [_ Hbest_old].
    simpl in Hbest_old.
    split.
    - unfold list_nonnegative.
      intros j Hj.
      assert (Hj_bound : 0 <= j < i + 1).
      {
        rewrite Zlength_sublist0 in Hj by lia.
        exact Hj.
      }
      rewrite Znth_sublist0 by lia.
      apply H5.
      lia.
    - rewrite Hprefix_split.
      simpl.
      intros x Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hin | [Hx | []]].
      + apply Hbest_old.
        exact Hin.
      + subst x.
        exact H.
  }
  Right.
  Exists nil 0.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg data 0 2).
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption;
      try reflexivity;
      try (unfold problem_68_pre; exact I);
      try exact Hnew_spec.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_2 : p068_pluck_entail_wit_2_2.
Proof.
  pre_process.
  subst output_size_2.
  destruct output_l_2 as [| old_value [| old_index rest]].
  - rewrite Zlength_correct in H15. simpl in H15. lia.
  - rewrite Zlength_correct in H15. simpl in H15. lia.
  - destruct rest as [| extra rest].
    + replace (0 - 0) with 0 in H by lia.
      rewrite Znth0_cons in H.
      assert (Hprefix_split :
                sublist 0 (i + 1) input_l =
                  sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      assert (Hprefix_len : length (sublist 0 i input_l) = Z.to_nat i).
      {
        rewrite sublist_length by lia.
        replace (i - 0) with i by lia.
        reflexivity.
      }
      assert (Hnew_spec :
                problem_68_spec (sublist 0 (i + 1) input_l)
                  (Znth i input_l 0 :: i :: nil)).
      {
        unfold problem_68_spec in *.
        destruct H16 as [_ Hbest_old].
        simpl in Hbest_old.
        destruct Hbest_old as
          [old_idx [Hidx_eq [Hnth [Heven_old [Hmin_old Hfirst_old]]]]].
        split.
        - unfold list_nonnegative.
          intros j Hj.
          assert (Hj_bound : 0 <= j < i + 1).
          {
            rewrite Zlength_sublist0 in Hj by lia.
            exact Hj.
          }
          rewrite Znth_sublist0 by lia.
          apply H7.
          lia.
        - rewrite Hprefix_split.
          simpl.
          exists (Z.to_nat i).
          split.
          + lia.
          + split.
            * rewrite nth_error_app2 by lia.
              rewrite Hprefix_len.
              replace (Z.to_nat i - Z.to_nat i)%nat with 0%nat by lia.
              reflexivity.
            * split.
              -- exact H1.
              -- split.
                 ++ intros x Hin Heven.
                    apply in_app_or in Hin.
                    destruct Hin as [Hin | [Hx | []]].
                    ** specialize (Hmin_old x Hin Heven).
                       lia.
                    ** subst x. lia.
                 ++ intros j Hj Hnth_cur.
                    rewrite app_nth1 in Hnth_cur by (rewrite Hprefix_len; lia).
                    assert (Hin_old :
                              In (nth j (sublist 0 i input_l) 0)
                                (sublist 0 i input_l)).
                    {
                      apply nth_In.
                      rewrite Hprefix_len.
                      lia.
                    }
                    assert (Heven_cur :
                              nth j (sublist 0 i input_l) 0 % 2 = 0).
                    {
                      rewrite Hnth_cur.
                      exact H1.
                    }
                    specialize (Hmin_old _ Hin_old Heven_cur).
                    lia.
      }
      Left. Left. Left.
      Exists (Znth i input_l 0 :: i :: nil) 2.
      change (replace_Znth 1 i
                (replace_Znth 0 (Znth i input_l 0)
                   (old_value :: old_index :: nil)))
        with (Znth i input_l 0 :: i :: nil).
      sep_apply_l_atomic
        (IntArray.full_to_seg data 2 (Znth i input_l 0 :: i :: nil)).
      rewrite IntArray.undef_seg_empty.
      split_pure_spatial.
      * cancel.
      * split_pures;
          dump_pre_spatial;
          try lia;
          try assumption;
          try reflexivity;
          try (unfold problem_68_pre; exact I);
          try exact Hnew_spec.
    + rewrite Zlength_correct in H15. simpl in H15. lia.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_1 : p068_pluck_entail_wit_2_1.
Proof.
  pre_process.
  subst output_size_2.
  subst output_l_2.
  assert (Hprefix_split :
            sublist 0 (i + 1) input_l =
              sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    reflexivity.
  }
  assert (Hprefix_len : length (sublist 0 i input_l) = Z.to_nat i).
  {
    rewrite sublist_length by lia.
    replace (i - 0) with i by lia.
    reflexivity.
  }
  assert (Hnew_spec :
            problem_68_spec (sublist 0 (i + 1) input_l)
              (Znth i input_l 0 :: i :: nil)).
  {
    unfold problem_68_spec in *.
    destruct H15 as [_ Hbest_old].
    simpl in Hbest_old.
    split.
    - unfold list_nonnegative.
      intros j Hj.
      assert (Hj_bound : 0 <= j < i + 1).
      {
        rewrite Zlength_sublist0 in Hj by lia.
        exact Hj.
      }
      rewrite Znth_sublist0 by lia.
      apply H6.
      lia.
    - rewrite Hprefix_split.
      simpl.
      exists (Z.to_nat i).
      split.
      + lia.
      + split.
        * rewrite nth_error_app2 by lia.
          rewrite Hprefix_len.
          replace (Z.to_nat i - Z.to_nat i)%nat with 0%nat by lia.
          reflexivity.
        * split.
          -- exact H0.
          -- split.
             ++ intros x Hin Heven.
                apply in_app_or in Hin.
                destruct Hin as [Hin | [Hx | []]].
                ** specialize (Hbest_old x Hin).
                   contradiction.
                ** subst x. lia.
             ++ intros j Hj Hnth.
                rewrite app_nth1 in Hnth by (rewrite Hprefix_len; lia).
                apply (Hbest_old (nth j (sublist 0 i input_l) 0)).
                ** apply nth_In.
                   rewrite Hprefix_len.
                   lia.
                ** rewrite Hnth.
                   exact H0.
  }
  Left. Left. Left.
  Exists (Znth i input_l 0 :: i :: nil) 2.
  sep_apply_l_atomic (IntArray.undef_missing_i_to_undef_seg_head data 1 2).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic (IntArray.seg_single data 1 i).
    sep_apply_l_atomic (IntArray.seg_single data 0 (Znth i input_l 0)).
    sep_apply_l_atomic
      (IntArray.seg_merge_to_seg data 0 1 2
         (Znth i input_l 0 :: nil) (i :: nil)).
    + dump_pre_spatial. lia.
    + simpl.
      split_pure_spatial.
      * cancel.
      * split_pures;
          dump_pre_spatial;
          try lia;
          try assumption;
          try reflexivity;
          try (unfold problem_68_pre; exact I);
          try exact Hnew_spec.
Qed.
