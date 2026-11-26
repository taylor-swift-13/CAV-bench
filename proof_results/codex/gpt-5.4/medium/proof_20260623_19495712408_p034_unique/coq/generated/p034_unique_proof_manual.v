Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Sorted.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260623_19495712408_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply H4. lia.
      * assert (k = i) by lia. subst k.
        replace (i - 0) with i in H by lia.
        exact H.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold list_not_contains.
      intros Hin.
      assert (Hi : i = n_pre) by lia.
      subst i.
      apply in_split in Hin.
      destruct Hin as [l1 [l2 Hl]].
      subst l.
      assert (Hk' : 0 <= Z.of_nat (length l1) < Zlength (l1 ++ x_pre :: l2)).
      { rewrite Zlength_app, Zlength_cons, !Zlength_correct. simpl. lia. }
      assert (Hk : 0 <= Z.of_nat (length l1) < n_pre).
      { rewrite H0. exact Hk'. }
      match goal with
      | Hnot : forall k : Z, 0 <= k < n_pre -> Znth k (l1 ++ x_pre :: l2) 0 <> x_pre |- _ =>
          specialize (Hnot _ Hk)
      end.
      assert (HZ : Znth (Z.of_nat (length l1)) (l1 ++ x_pre :: l2) 0 = x_pre).
      {
        rewrite app_Znth2 by (rewrite Zlength_correct; lia).
        replace (Z.of_nat (length l1) - Zlength l1) with 0 by
          (rewrite Zlength_correct; lia).
        reflexivity.
      }
      match goal with
      | Hnot : Znth (Z.of_nat (length l1)) (l1 ++ x_pre :: l2) 0 <> x_pre |- _ =>
          contradiction
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. discriminate.
    + dump_pre_spatial. unfold list_contains.
      assert (Hin : In (Znth i l 0) l).
      {
        assert (Hi_range : 0 <= i < Zlength l) by lia.
        unfold Znth.
        apply nth_In.
        rewrite Zlength_correct in Hi_range.
        lia.
      }
      replace (i - 0) with i in * by lia.
      first
        [ rewrite H in Hin
        | rewrite <- H in Hin ];
      exact Hin.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr  |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int  |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    apply IntArray.undef_full_to_undef_seg.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold unique_first_loop, seen_values.
      split.
      * lia.
      * unfold sublist. simpl. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ Znth i input_l 0 :: nil).
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
  - assert (Happ :
        forall seen xs ys,
          seen_values_aux seen (xs ++ ys) =
          seen_values_aux (seen_values_aux seen xs) ys).
    {
      intros seen xs.
      revert seen.
      induction xs as [|a xs IH]; intros seen ys; simpl.
      - reflexivity.
      - destruct (in_dec Z.eq_dec a seen); simpl.
        + apply IH.
        + rewrite IH. reflexivity.
    }
    split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons. simpl.
      lia.
    + dump_pre_spatial.
      unfold unique_first_loop in *.
      destruct H15 as [Hrange Hseen].
      split.
      * lia.
      * subst output_l_2.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (@sublist_single Z 0 i input_l) by lia.
        unfold seen_values at 1 2.
        rewrite Happ.
        simpl.
        unfold seen_values in H1.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) (seen_values_aux nil (sublist 0 i input_l))) as [Hin | Hnin].
        { exfalso. unfold list_not_contains in H1. contradiction. }
        reflexivity.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size l_size_pre).
  - assert (Happ :
        forall seen xs ys,
          seen_values_aux seen (xs ++ ys) =
          seen_values_aux (seen_values_aux seen xs) ys).
    {
      intros seen xs.
      revert seen.
      induction xs as [|a xs IH]; intros seen ys; simpl.
      - reflexivity.
      - destruct (in_dec Z.eq_dec a seen); simpl.
        + apply IH.
        + rewrite IH. reflexivity.
    }
    split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial.
      unfold unique_first_loop in *.
      destruct H15 as [Hrange Hseen].
      split.
      * lia.
      * subst output_l_2.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (@sublist_single Z 0 i input_l) by lia.
        unfold seen_values at 1 2.
        rewrite Happ.
        simpl.
        unfold seen_values in H1.
        destruct (in_dec Z.eq_dec (Znth i input_l 0) (seen_values_aux nil (sublist 0 i input_l))) as [Hin | Hnin].
        { reflexivity. }
        exfalso. unfold list_contains in H1. contradiction.
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 l_size_pre sorted_full_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2).
    cancel (IntArray.full l_pre l_size_pre input_l).
  - assert (Hi : i = l_size_pre) by lia.
    subst i.
    unfold unique_first_loop in H16.
    destruct H16 as [Hrange Hseen].
    rewrite (sublist_self input_l l_size_pre) in Hseen by exact H9.
    subst output_l_2.
    assert (Hsorted : Sorted Z.le sorted_l).
    {
      unfold sorted_int_list_by in H2.
      simpl in H2.
      exact H2.
    }
    assert (Hseen_nodup_aux :
      forall seen rest,
        NoDup seen ->
        NoDup (seen_values_aux seen rest)).
    {
      intros acc rest.
      revert acc.
      induction rest as [|x xs IH]; intros acc Hnd; simpl.
      - exact Hnd.
      - destruct (in_dec Z.eq_dec x acc).
        + apply IH. exact Hnd.
        + apply IH.
          apply NoDup_app.
          * exact Hnd.
          * constructor.
            -- intro Hin. contradiction.
            -- constructor.
          * intros y Hy Hyx.
            simpl in Hyx.
            destruct Hyx as [Hyx | []].
            subst y. contradiction.
    }
    assert (Hseen_in_aux :
      forall seen rest z,
        NoDup seen ->
        (In z (seen_values_aux seen rest) <-> In z seen \/ In z rest)).
    {
      intros acc rest.
      revert acc.
      induction rest as [|x xs IH]; intros acc z0 Hnd; simpl.
      - tauto.
      - destruct (in_dec Z.eq_dec x acc) as [Hin_acc | Hnotin_acc].
        + rewrite IH by exact Hnd.
          simpl.
          split; intro Hin.
          * destruct Hin as [Hin | Hin].
            -- left; exact Hin.
            -- right. right. exact Hin.
          * destruct Hin as [Hin | [Heq | Hin]].
            -- left; exact Hin.
            -- left. subst z0. exact Hin_acc.
            -- right. exact Hin.
        + assert (Hnd' : NoDup (acc ++ x :: nil)).
          {
            apply NoDup_app.
            * exact Hnd.
            * constructor.
              -- intro Hin. contradiction.
              -- constructor.
            * intros y Hy Hyx.
              simpl in Hyx.
              destruct Hyx as [Hyx | []].
              subst y. contradiction.
          }
          rewrite IH by exact Hnd'.
          rewrite in_app_iff.
          simpl.
          tauto.
    }
    assert (Hseen_nodup : NoDup (seen_values input_l)).
    {
      unfold seen_values.
      apply Hseen_nodup_aux.
      constructor.
    }
    assert (Hsorted_nodup : NoDup sorted_l).
    {
      eapply Permutation_NoDup.
      - exact H3.
      - exact Hseen_nodup.
    }
    assert (Hseen_in :
      forall z, In z input_l <-> In z (seen_values input_l)).
    {
      intro z.
      unfold seen_values.
      specialize (Hseen_in_aux nil input_l z).
      simpl in Hseen_in_aux.
      specialize (Hseen_in_aux (NoDup_nil _)).
      tauto.
    }
    assert (Hspec_in :
      forall z, In z input_l <-> In z sorted_l).
    {
      intro z.
      split; intro Hin.
      - eapply Permutation_in.
        { exact H3. }
        apply (proj1 (Hseen_in z)).
        exact Hin.
      - apply (proj2 (Hseen_in z)).
        eapply Permutation_in.
        { exact (Permutation_sym H3). }
        exact Hin.
    }
    split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold problem_34_spec.
      split.
      * exact Hsorted.
      * split.
        -- exact Hsorted_nodup.
        -- exact Hspec_in.
Qed.
