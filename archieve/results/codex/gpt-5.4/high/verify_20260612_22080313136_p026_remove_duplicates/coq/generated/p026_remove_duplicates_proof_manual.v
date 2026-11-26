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
From SimpleC.EE.CAV.verify_20260612_22080313136_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p026_remove_duplicates.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold list_not_contains.
      simpl.
      tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  prop_apply (IntArray.seg_Zlength a_pre 0 n_pre l).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold list_not_contains in *.
      intro Hin.
      rewrite (sublist_split 0 (i + 1) i l) in Hin by lia.
      rewrite (sublist_single 0 i l) in Hin by lia.
      rewrite in_app_iff in Hin.
      simpl in Hin.
      destruct Hin as [Hin | [Hin | Hin]].
      * contradiction.
      * apply H.
        replace (i - 0) with i by lia.
        exact Hin.
      * contradiction.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.seg_Zlength a_pre 0 n_pre l).
  Intros_p Hlen.
  right.
  split; [reflexivity |].
  split.
  - assert (Hi : i = n_pre) by lia.
    subst i.
    unfold list_not_contains in *.
    rewrite (sublist_self l n_pre) in H5 by exact H2.
    exact H5.
  - split; [exact H2 | exact H6].
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  left.
  split.
  - discriminate.
  - split.
    + unfold list_contains.
      assert (Hself : sublist 0 n_pre l = l).
      { rewrite (sublist_self l n_pre) by exact H3. reflexivity. }
      rewrite <- Hself.
      rewrite (sublist_split 0 n_pre (i + 1) l) by lia.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite <- app_assoc.
      replace x_pre with (Znth i l 0).
      2: {
        replace (i - 0) with i in H by lia.
        exact H.
      }
      change (In (Znth i l 0) (sublist 0 i l ++ Znth i l 0 :: sublist (i + 1) n_pre l)).
      apply in_or_app.
      right.
      simpl.
      auto.
    + split; [exact H3 | exact H7].
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_1 :
  p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 numbers_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 numbers_size_pre).
  rewrite (IntArray.seg_empty retval_3 0 0).
  rewrite (IntArray.seg_empty retval_4 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 numbers_size_pre).
    cancel (IntArray.undef_seg retval_3 0 numbers_size_pre).
    cancel (IntArray.undef_seg retval_4 0 numbers_size_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold remove_duplicates_first_loop, seen_values, duplicate_values.
      simpl.
      repeat split; auto; try lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_7 :
  p026_remove_duplicates_entail_wit_7.
Proof.
  pre_process.
  prop_apply (IntArray.seg_Zlength has1 0 has1_size has1_l_2).
  Intros_p Hlen1.
  prop_apply (IntArray.seg_Zlength has2 0 has2_size has2_l_2).
  Intros_p Hlen2.
  Exists (@nil Z) has2_l_2 has1_l_2.
  rewrite (IntArray.seg_empty data 0 0).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.undef_seg data 0 numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.undef_seg has2 has2_size numbers_size_pre).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Hi : i = numbers_size_pre) by lia.
      subst i.
      exact H12.
    + dump_pre_spatial.
      unfold remove_duplicates_second_loop.
      split; [lia |].
      unfold filter_not_in.
      reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_1 :
  p026_remove_duplicates_entail_wit_8_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ Znth i input_l 0 :: nil) has2_l_2 has1_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.undef_seg has2 has2_size numbers_size_pre).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. first [assumption | lia | auto].
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial.
      rewrite Zlength_app.
      simpl.
      rewrite H18.
      reflexivity.
    + dump_pre_spatial.
      match goal with
      | Hloop : remove_duplicates_first_loop input_l numbers_size_pre has1_l_2 has2_l_2
        |- remove_duplicates_first_loop input_l numbers_size_pre has1_l_2 has2_l_2 => exact Hloop
      end.
    + dump_pre_spatial.
      assert (Hfilter_snoc :
        forall ds ys x,
          filter_not_in ds (ys ++ x :: nil) =
          filter_not_in ds ys ++
            (if in_dec Z.eq_dec x ds then nil else x :: nil)).
      {
        intros ds ys.
        induction ys as [| y ys IH]; intros x; simpl.
        - destruct (in_dec Z.eq_dec x ds); reflexivity.
        - destruct (in_dec Z.eq_dec y ds); simpl; rewrite IH; reflexivity.
      }
      match goal with
      | Hloop : remove_duplicates_second_loop _ _ _ _ |- _ =>
          unfold remove_duplicates_second_loop in Hloop;
          destruct Hloop as [Hrange Hout]
      end.
      split; [lia |].
      subst output_l_2.
      replace (sublist 0 (i + 1) input_l)
        with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      2: {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      rewrite Hfilter_snoc.
      destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2) as [Hin | Hnot].
      * exfalso.
        unfold list_not_contains in H1.
        apply H1.
        exact Hin.
      * reflexivity.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_2 :
  p026_remove_duplicates_entail_wit_8_2.
Proof.
  pre_process.
  Exists output_l_2 has2_l_2 has1_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
    cancel (IntArray.undef_seg has2 has2_size numbers_size_pre).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. first [assumption | lia | auto].
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hloop : remove_duplicates_first_loop input_l numbers_size_pre has1_l_2 has2_l_2
        |- remove_duplicates_first_loop input_l numbers_size_pre has1_l_2 has2_l_2 => exact Hloop
      end.
    + dump_pre_spatial.
      assert (Hfilter_snoc :
        forall ds ys x,
          filter_not_in ds (ys ++ x :: nil) =
          filter_not_in ds ys ++
            (if in_dec Z.eq_dec x ds then nil else x :: nil)).
      {
        intros ds ys.
        induction ys as [| y ys IH]; intros x; simpl.
        - destruct (in_dec Z.eq_dec x ds); reflexivity.
        - destruct (in_dec Z.eq_dec y ds); simpl; rewrite IH; reflexivity.
      }
      match goal with
      | Hloop : remove_duplicates_second_loop _ _ _ _ |- _ =>
          unfold remove_duplicates_second_loop in Hloop;
          destruct Hloop as [Hrange Hout]
      end.
      match goal with
      | Hc : list_contains (Znth i input_l 0) has2_l_2 |- _ =>
          unfold list_contains in Hc
      end.
      split; [lia |].
      subst output_l_2.
      replace (sublist 0 (i + 1) input_l)
        with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      2: {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      rewrite Hfilter_snoc.
      destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2) as [Hin | Hnot].
      * rewrite app_nil_r. reflexivity.
      * exfalso. apply Hnot. exact H1.
Qed.
