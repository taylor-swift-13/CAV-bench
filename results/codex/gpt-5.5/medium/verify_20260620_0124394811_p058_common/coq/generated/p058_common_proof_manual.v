Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260620_0124394811_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p058_common.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold list_not_contains; simpl; intros Hnil; inversion Hnil.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold list_not_contains in *.
  intros Hin.
  rewrite (sublist_split 0 (i + 1) i l) in Hin by lia.
  rewrite (sublist_single 0 i l) in Hin by lia.
  rewrite in_app_iff in Hin.
  simpl in Hin.
  destruct Hin as [Hin | [Hin | Hin]]; [auto | | contradiction].
  exfalso.
  apply H.
  replace (i - 0) with i by lia.
  exact Hin.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold list_not_contains in *.
  assert (Hi : i = n_pre) by lia.
  subst i.
  rewrite (sublist_self l n_pre) in H3 by exact H2.
  exact H3.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold list_contains.
  replace (i - 0) with i in H by lia.
  rewrite <- H.
  unfold Znth.
  apply nth_In.
  apply Nat2Z.inj_lt.
  rewrite Z2Nat.id by lia.
  rewrite <- Zlength_correct.
  lia.
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  rewrite IntArray.seg_empty.
  sep_apply_l_atomic (IntArray.full_to_seg l1_pre l1_size_pre input_l1).
  sep_apply_l_atomic (IntArray.full_to_seg l2_pre l2_size_pre input_l2).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l1_size_pre).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try exact H; try exact H0; try exact H1;
      try exact H2; try exact H3; try exact H4; try exact H5; try exact H6; try exact H7.
    + rewrite Zlength_nil; reflexivity.
    + unfold common_first_loop, common_values, common_values_aux.
      split; [lia |].
      change (sublist 0 0 input_l1) with (@nil Z).
      reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_4_1 : p058_common_entail_wit_4_1.
Proof.
  pre_process.
  replace (i - 0) with i in * by lia.
  Exists (output_l_2 ++ [Znth i input_l1 0]).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1)
      (output_l_2 ++ [Znth i input_l1 0])).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.seg l1_pre 0 l1_size_pre input_l1).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (IntArray.undef_seg data (output_size + 1) l1_size_pre).
  - split_pures; dump_pre_spatial; try lia; try exact H; try exact H0; try exact H1;
      try exact H2; try exact H3; try exact H4; try exact H5; try exact H6; try exact H7;
      try exact H8; try exact H9; try exact H10; try exact H11; try exact H12; try exact H13;
      try exact H14; try exact H15; try exact H16; try exact H17; try exact H18; try exact H19;
      try exact H20; try exact H21; try exact H22.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + unfold common_first_loop in *.
      destruct H21 as [_ Hloop].
      split; [lia |].
      rewrite Hloop.
      unfold list_contains, list_not_contains in *.
      assert (Hsub :
        sublist 0 (i + 1) input_l1 =
        sublist 0 i input_l1 ++ [Znth i input_l1 0]).
      {
        rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
        rewrite (sublist_single 0 i input_l1) by lia.
        reflexivity.
      }
      rewrite Hsub.
      unfold common_values.
      assert (Happend : forall seen xs,
        common_values_aux seen (xs ++ [Znth i input_l1 0]) input_l2 =
        common_values_aux (common_values_aux seen xs input_l2)
          [Znth i input_l1 0] input_l2).
      {
        intros acc xs.
        revert acc.
        induction xs as [| y ys IH]; intros acc; simpl; auto.
        destruct (in_dec Z.eq_dec y acc); auto.
        destruct (in_dec Z.eq_dec y input_l2); auto.
      }
      rewrite Happend.
      unfold common_values in Hloop.
      rewrite <- Hloop.
      simpl.
      destruct (in_dec Z.eq_dec (Znth i input_l1 0) output_l_2) as [Hin_out | Hnot_out].
      * contradiction.
      * destruct (in_dec Z.eq_dec (Znth i input_l1 0) input_l2) as [Hin_l2 | Hnot_l2].
        -- reflexivity.
        -- contradiction.
Qed.

Lemma proof_of_p058_common_entail_wit_4_2 : p058_common_entail_wit_4_2.
Proof.
  pre_process.
  replace (i - 0) with i in * by lia.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.seg l1_pre 0 l1_size_pre input_l1).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - split_pures; dump_pre_spatial; try lia; try exact H; try exact H0; try exact H1;
      try exact H2; try exact H3; try exact H4; try exact H5; try exact H6; try exact H7;
      try exact H8; try exact H9; try exact H10; try exact H11; try exact H12; try exact H13;
      try exact H14; try exact H15; try exact H16; try exact H17; try exact H18; try exact H19;
      try exact H20; try exact H21; try exact H22.
    unfold common_first_loop in *.
    destruct H21 as [_ Hloop].
    split; [lia |].
    rewrite Hloop.
    unfold list_not_contains in *.
    assert (Hsub :
      sublist 0 (i + 1) input_l1 =
      sublist 0 i input_l1 ++ [Znth i input_l1 0]).
    {
      rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
      rewrite (sublist_single 0 i input_l1) by lia.
      reflexivity.
    }
    rewrite Hsub.
    unfold common_values.
    assert (Happend : forall seen xs,
      common_values_aux seen (xs ++ [Znth i input_l1 0]) input_l2 =
      common_values_aux (common_values_aux seen xs input_l2)
        [Znth i input_l1 0] input_l2).
    {
      intros acc xs.
      revert acc.
      induction xs as [| y ys IH]; intros acc; simpl; auto.
      destruct (in_dec Z.eq_dec y acc); auto.
      destruct (in_dec Z.eq_dec y input_l2); auto.
    }
    rewrite Happend.
    unfold common_values in Hloop.
    rewrite <- Hloop.
    simpl.
    destruct (in_dec Z.eq_dec (Znth i input_l1 0) output_l_2); [contradiction |].
    destruct (in_dec Z.eq_dec (Znth i input_l1 0) input_l2); [contradiction | reflexivity].
Qed.

Lemma proof_of_p058_common_entail_wit_4_3 : p058_common_entail_wit_4_3.
Proof.
  pre_process.
  replace (i - 0) with i in * by lia.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.seg l1_pre 0 l1_size_pre input_l1).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - split_pures; dump_pre_spatial; try lia; try exact H; try exact H0; try exact H1;
      try exact H2; try exact H3; try exact H4; try exact H5; try exact H6; try exact H7;
      try exact H8; try exact H9; try exact H10; try exact H11; try exact H12; try exact H13;
      try exact H14; try exact H15; try exact H16; try exact H17; try exact H18; try exact H19.
    unfold common_first_loop in *.
    destruct H18 as [_ Hloop].
    split; [lia |].
    rewrite Hloop.
    unfold list_contains in *.
    assert (Hsub :
      sublist 0 (i + 1) input_l1 =
      sublist 0 i input_l1 ++ [Znth i input_l1 0]).
    {
      rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
      rewrite (sublist_single 0 i input_l1) by lia.
      reflexivity.
    }
    rewrite Hsub.
    unfold common_values.
    assert (Happend : forall seen xs,
      common_values_aux seen (xs ++ [Znth i input_l1 0]) input_l2 =
      common_values_aux (common_values_aux seen xs input_l2)
        [Znth i input_l1 0] input_l2).
    {
      intros acc xs.
      revert acc.
      induction xs as [| y ys IH]; intros acc; simpl; auto.
      destruct (in_dec Z.eq_dec y acc); auto.
      destruct (in_dec Z.eq_dec y input_l2); auto.
    }
    rewrite Happend.
    unfold common_values in Hloop.
    rewrite <- Hloop.
    simpl.
    destruct (in_dec Z.eq_dec (Znth i input_l1 0) output_l_2); [reflexivity | contradiction].
Qed.

Lemma proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  sep_apply_l_atomic (IntArray.seg_to_full l1_pre 0 l1_size_pre input_l1).
  replace (l1_pre + 0 * sizeof ( INT )) with l1_pre by lia.
  sep_apply_l_atomic (IntArray.seg_to_full l2_pre 0 l2_size_pre input_l2).
  replace (l2_pre + 0 * sizeof ( INT )) with l2_pre by lia.
  replace (l1_size_pre - 0) with l1_size_pre by lia.
  replace (l2_size_pre - 0) with l2_size_pre by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try exact H; try exact H0; try exact H1;
      try exact H2; try exact H3; try exact H4; try exact H5; try exact H6; try exact H7;
      try exact H8; try exact H9; try exact H10; try exact H11; try exact H12; try exact H13;
      try exact H14; try exact H15; try exact H16; try exact H17; try exact H18; try exact H19.
    unfold problem_58_spec.
    split.
    + intros x.
      unfold common_first_loop in H19.
      destruct H19 as [_ Hcommon].
      assert (Hi : i = l1_size_pre) by lia.
      subst i.
      rewrite sublist_self in Hcommon by lia.
      rewrite Hcommon in H3.
      unfold common_values in H3.
      assert (Hmem : forall seen rest l2 x,
        In x (common_values_aux seen rest l2) <->
        In x seen \/ (In x rest /\ In x l2)).
      {
        intros seen rest.
        revert seen.
        induction rest as [| a rest IH]; intros seen l2 x0; simpl.
        - tauto.
        - destruct (in_dec Z.eq_dec a seen) as [Hin_seen | Hnot_seen].
          + rewrite IH.
            split.
            * intros [Hin | [Hrest Hl2]].
              -- left; exact Hin.
              -- right; split; [right; exact Hrest | exact Hl2].
            * intros [Hin | [[Ha | Hrest] Hl2]].
              -- left; exact Hin.
              -- subst; left; exact Hin_seen.
              -- right; split; assumption.
          + destruct (in_dec Z.eq_dec a l2) as [Hin_l2 | Hnot_l2].
            * rewrite IH.
              rewrite in_app_iff; simpl.
              split.
              -- intros [[Hin_seen | [Ha | []]] | [Hrest Hl2]].
                 ++ left; exact Hin_seen.
                 ++ right; split; [left; exact Ha | subst; exact Hin_l2].
                 ++ right; split; [right; exact Hrest | exact Hl2].
              -- intros [Hin_seen | [[Ha | Hrest] Hl2]].
                 ++ left; left; exact Hin_seen.
                 ++ left; right; left; exact Ha.
                 ++ right; split; assumption.
            * rewrite IH.
              split.
              -- intros [Hin_seen | [Hrest Hl2]].
                 ++ left; exact Hin_seen.
                 ++ right; split; [right; exact Hrest | exact Hl2].
              -- intros [Hin_seen | [[Ha | Hrest] Hl2]].
                 ++ left; exact Hin_seen.
                 ++ subst; contradiction.
                 ++ right; split; assumption.
      }
      split; intro Hin.
      * apply (Permutation_in x (Permutation_sym H3)) in Hin.
        apply Hmem in Hin.
        simpl in Hin.
        tauto.
      * apply (Permutation_in x H3).
        apply Hmem.
        simpl.
        tauto.
    + split.
      * unfold sorted_int_list_by in H2.
        exact H2.
      * apply Permutation_NoDup with (l := output_l_2); [exact H3 |].
        unfold common_first_loop in H19.
        destruct H19 as [_ Hcommon].
        assert (Hi : i = l1_size_pre) by lia.
        subst i.
        rewrite sublist_self in Hcommon by lia.
        rewrite Hcommon.
        unfold common_values.
        assert (Hnodup : forall seen rest l2,
          NoDup seen ->
          NoDup (common_values_aux seen rest l2)).
        {
          intros seen rest.
          revert seen.
          induction rest as [| a rest IH]; intros seen l2 Hseen; simpl; auto.
          destruct (in_dec Z.eq_dec a seen) as [Hin_seen | Hnot_seen].
          - apply IH; exact Hseen.
          - destruct (in_dec Z.eq_dec a l2) as [Hin_l2 | Hnot_l2].
            + apply IH.
              apply NoDup_app.
              * exact Hseen.
              * constructor; [simpl; tauto | constructor].
              * intros y Hy Hy_single.
                simpl in Hy_single.
                destruct Hy_single as [Hy_eq | []].
                subst; contradiction.
            + apply IH; exact Hseen.
        }
        apply Hnodup.
        constructor.
Qed.
