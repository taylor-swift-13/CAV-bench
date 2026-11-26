Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
Import ListNotations.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260704_12143629128_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p058_common.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  Exists nil l.
  rewrite (IntArray.seg_empty a_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. unfold list_not_contains. simpl. tauto.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  Exists prefix_2 suffix_2.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 i prefix_2).
    cancel (IntArray.seg a_pre i n_pre suffix_2).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold list_contains.
      rewrite H1.
      apply in_or_app.
      right.
      destruct suffix_2 as [| a suffix].
      * rewrite H1 in H5.
        rewrite Zlength_app, Zlength_nil in H5.
        rewrite <- H2 in H5.
        simpl in H5.
        lia.
      * simpl in H.
        replace (i - i) with 0 in H by lia.
        change (Znth 0 (a :: suffix) 0) with a in H.
        simpl.
        left.
        subst x_pre.
        reflexivity.
Qed.

Lemma proof_of_contains_entail_wit_3 : contains_entail_wit_3.
Proof.
  pre_process.
  assert (Hsuf_len : Zlength suffix_2 = n_pre - i).
  {
    rewrite H1 in H5.
    rewrite Zlength_app in H5.
    lia.
  }
  assert (Hsuf_pos : 0 < Zlength suffix_2) by lia.
  assert (Hsuf_decomp : suffix_2 = Znth 0 suffix_2 0 :: sublist 1 (n_pre - i) suffix_2).
  {
    rewrite <- (sublist_self suffix_2 (n_pre - i)) at 1 by (symmetry; exact Hsuf_len).
    rewrite (sublist_split 0 (n_pre - i) 1 suffix_2) by lia.
    replace (sublist 0 1 suffix_2) with (Znth 0 suffix_2 0 :: nil).
    2: { symmetry. apply (sublist_single 0 0 suffix_2). lia. }
    simpl. reflexivity.
  }
  sep_apply_l_atomic (IntArray.seg_split_to_seg a_pre i (i + 1) n_pre suffix_2).
  - dump_pre_spatial. lia.
  - replace (i + 1 - i) with 1 by lia.
    replace (sublist 0 1 suffix_2) with (Znth 0 suffix_2 0 :: nil).
    2: { symmetry. apply (sublist_single 0 0 suffix_2). lia. }
    sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i (i + 1) prefix_2 (Znth 0 suffix_2 0 :: nil)).
    + dump_pre_spatial. lia.
    + Exists (prefix_2 ++ Znth 0 suffix_2 0 :: nil) (sublist 1 (n_pre - i) suffix_2).
      split_pure_spatial.
      * cancel.
      * split_pures.
        -- dump_pre_spatial.
           rewrite H1.
           rewrite <- (sublist_self suffix_2 (n_pre - i)) at 1 by (symmetry; exact Hsuf_len).
           rewrite (sublist_split 0 (n_pre - i) 1 suffix_2) by lia.
           replace (sublist 0 1 suffix_2) with (Znth 0 suffix_2 0 :: nil).
           2: { symmetry. apply (sublist_single 0 0 suffix_2). lia. }
           rewrite <- app_assoc.
           simpl.
           reflexivity.
        -- dump_pre_spatial.
           rewrite Zlength_app.
           rewrite Zlength_cons.
           rewrite Zlength_nil.
           lia.
        -- dump_pre_spatial. lia.
        -- dump_pre_spatial. lia.
        -- dump_pre_spatial. exact H5.
        -- dump_pre_spatial.
           unfold list_not_contains in *.
           intros Hin.
           apply in_app_or in Hin.
           destruct Hin as [Hin | Hin].
           ++ apply H6. exact Hin.
           ++ simpl in Hin.
              destruct Hin as [Hin | Hin].
              ** subst x_pre.
                 replace (i - i) with 0 in H by lia.
                 contradiction.
              ** contradiction.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  assert (Hlen_prefix : Zlength prefix = n_pre) by lia.
  assert (Hi : i = n_pre) by lia.
  subst i.
  assert (Hsuf_nil : suffix = nil).
  {
    assert (Hlen_suffix : Zlength suffix = 0).
    {
      rewrite H0 in H4.
      rewrite Zlength_app in H4.
      rewrite Hlen_prefix in H4.
      lia.
    }
    destruct suffix as [| a suffix].
    - reflexivity.
    - rewrite Zlength_cons in Hlen_suffix.
      pose proof (Zlength_nonneg suffix).
      lia.
  }
  subst suffix.
  rewrite app_nil_r in H0.
  subst l.
  sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 (Zlength prefix) n_pre prefix nil).
  - dump_pre_spatial. lia.
  - rewrite app_nil_r.
    repeat (split_pure_spatial || split_pures).
    + cancel.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H4.
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l1_size_pre).
  sep_apply_l_atomic (IntArray.full_to_seg l2_pre l2_size_pre input_l2).
  Exists nil nil input_l1.
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg retval_2 0 l1_size_pre).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. rewrite app_nil_l. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial.
      unfold common_first_loop, common_values.
      split.
      * lia.
      * rewrite Zsublist_nil by lia.
        reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_4_1 : p058_common_entail_wit_4_1.
Proof.
  pre_process.
  assert (Haux_app : forall seen rest tail l2,
    common_values_aux seen (rest ++ tail) l2 =
    common_values_aux (common_values_aux seen rest l2) tail l2).
  {
    intros seen rest.
    revert seen.
    induction rest as [| a rest IH]; intros seen tail l2; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec a seen).
      + apply IH.
      + destruct (in_dec Z.eq_dec a l2).
        * rewrite IH. reflexivity.
        * apply IH.
  }
  assert (Hsub_i1 : sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ Znth i input_l1 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
    rewrite (sublist_single 0 i input_l1) by lia.
    reflexivity.
  }
  assert (Hsub_i : sublist 0 i input_l1 = prefix_2).
  {
    rewrite H16.
    rewrite (sublist_split_app_l 0 i prefix_2 suffix_2) by (rewrite H17; lia).
    rewrite H17.
    apply sublist_self.
    reflexivity.
  }
  Exists (output_l_2 ++ Znth i input_l1 0 :: nil) (sublist 0 (i + 1) input_l1) (sublist (i + 1) l1_size_pre input_l1).
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ Znth i input_l1 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) l1_size_pre).
  - dump_pre_spatial. exact H7.
  - dump_pre_spatial. exact H8.
  - dump_pre_spatial. exact H9.
  - dump_pre_spatial. exact H10.
  - dump_pre_spatial. exact H11.
  - dump_pre_spatial. exact H12.
  - dump_pre_spatial. exact H14.
  - dump_pre_spatial. exact H15.
  - dump_pre_spatial.
    rewrite <- (sublist_self input_l1 l1_size_pre) at 1 by exact H11.
    rewrite (sublist_split 0 l1_size_pre (i + 1) input_l1) by lia.
    reflexivity.
  - dump_pre_spatial.
    rewrite Hsub_i1.
    rewrite Hsub_i.
    rewrite H17.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite H22.
    lia.
  - dump_pre_spatial.
    unfold common_first_loop in *.
    destruct H23 as [Hrange Hloop].
    split.
    + lia.
    + subst output_l_2.
      unfold common_values.
      rewrite Hsub_i1.
      rewrite Haux_app.
      simpl.
      unfold list_not_contains in H4.
      unfold list_contains in H0.
      destruct (in_dec Z.eq_dec (Znth i input_l1 0) (common_values_aux [] (sublist 0 i input_l1) input_l2)) as [Hin_seen | Hnot_seen].
      * exfalso. apply H4. exact Hin_seen.
      * destruct (in_dec Z.eq_dec (Znth i input_l1 0) input_l2) as [Hin_l2 | Hnot_l2].
        -- reflexivity.
        -- exfalso. apply Hnot_l2. exact H0.
Qed.

Lemma proof_of_p058_common_entail_wit_4_2 : p058_common_entail_wit_4_2.
Proof.
  pre_process.
  assert (Haux_app : forall seen rest tail l2,
    common_values_aux seen (rest ++ tail) l2 =
    common_values_aux (common_values_aux seen rest l2) tail l2).
  {
    intros seen rest.
    revert seen.
    induction rest as [| a rest IH]; intros seen tail l2; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec a seen).
      + apply IH.
      + destruct (in_dec Z.eq_dec a l2).
        * rewrite IH. reflexivity.
        * apply IH.
  }
  assert (Hsub_i1 : sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ Znth i input_l1 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
    rewrite (sublist_single 0 i input_l1) by lia.
    reflexivity.
  }
  assert (Hsub_i : sublist 0 i input_l1 = prefix_2).
  {
    rewrite H16.
    rewrite (sublist_split_app_l 0 i prefix_2 suffix_2) by (rewrite H17; lia).
    rewrite H17.
    apply sublist_self.
    reflexivity.
  }
  Exists output_l_2 (sublist 0 (i + 1) input_l1) (sublist (i + 1) l1_size_pre input_l1).
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - dump_pre_spatial. exact H7.
  - dump_pre_spatial. exact H8.
  - dump_pre_spatial. exact H9.
  - dump_pre_spatial. exact H10.
  - dump_pre_spatial. exact H11.
  - dump_pre_spatial. exact H12.
  - dump_pre_spatial. exact H14.
  - dump_pre_spatial. exact H15.
  - dump_pre_spatial.
    rewrite <- (sublist_self input_l1 l1_size_pre) at 1 by exact H11.
    rewrite (sublist_split 0 l1_size_pre (i + 1) input_l1) by lia.
    reflexivity.
  - dump_pre_spatial.
    rewrite Hsub_i1.
    rewrite Hsub_i.
    rewrite H17.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. exact H20.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. exact H22.
  - dump_pre_spatial.
    unfold common_first_loop in *.
    destruct H23 as [Hrange Hloop].
    split.
    + lia.
    + subst output_l_2.
      unfold common_values.
      rewrite Hsub_i1.
      rewrite Haux_app.
      simpl.
      unfold list_not_contains in H0, H4.
      destruct (in_dec Z.eq_dec (Znth i input_l1 0) (common_values_aux [] (sublist 0 i input_l1) input_l2)) as [Hin_seen | Hnot_seen].
      * exfalso. apply H4. exact Hin_seen.
      * destruct (in_dec Z.eq_dec (Znth i input_l1 0) input_l2) as [Hin_l2 | Hnot_l2].
        -- exfalso. apply H0. exact Hin_l2.
        -- reflexivity.
Qed.

Lemma proof_of_p058_common_entail_wit_4_3 : p058_common_entail_wit_4_3.
Proof.
  pre_process.
  assert (Haux_app : forall seen rest tail l2,
    common_values_aux seen (rest ++ tail) l2 =
    common_values_aux (common_values_aux seen rest l2) tail l2).
  {
    intros seen rest.
    revert seen.
    induction rest as [| a rest IH]; intros seen tail l2; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec a seen).
      + apply IH.
      + destruct (in_dec Z.eq_dec a l2).
        * rewrite IH. reflexivity.
        * apply IH.
  }
  assert (Hsub_i1 : sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ Znth i input_l1 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
    rewrite (sublist_single 0 i input_l1) by lia.
    reflexivity.
  }
  assert (Hsub_i : sublist 0 i input_l1 = prefix_2).
  {
    rewrite H13.
    rewrite (sublist_split_app_l 0 i prefix_2 suffix_2) by (rewrite H14; lia).
    rewrite H14.
    apply sublist_self.
    reflexivity.
  }
  Exists output_l_2 (sublist 0 (i + 1) input_l1) (sublist (i + 1) l1_size_pre input_l1).
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - dump_pre_spatial. exact H4.
  - dump_pre_spatial. exact H5.
  - dump_pre_spatial. exact H6.
  - dump_pre_spatial. exact H7.
  - dump_pre_spatial. exact H8.
  - dump_pre_spatial. exact H9.
  - dump_pre_spatial. exact H11.
  - dump_pre_spatial. exact H12.
  - dump_pre_spatial.
    rewrite <- (sublist_self input_l1 l1_size_pre) at 1 by exact H8.
    rewrite (sublist_split 0 l1_size_pre (i + 1) input_l1) by lia.
    reflexivity.
  - dump_pre_spatial.
    rewrite Hsub_i1.
    rewrite Hsub_i.
    rewrite H14.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. exact H17.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. exact H19.
  - dump_pre_spatial.
    unfold common_first_loop in *.
    destruct H20 as [Hrange Hloop].
    split.
    + lia.
    + subst output_l_2.
      unfold common_values.
      rewrite Hsub_i1.
      rewrite Haux_app.
      simpl.
      unfold list_contains in H1.
      destruct (in_dec Z.eq_dec (Znth i input_l1 0) (common_values_aux [] (sublist 0 i input_l1) input_l2)) as [Hin_seen | Hnot_seen].
      * reflexivity.
      * exfalso. apply Hnot_seen. exact H1.
Qed.

Lemma proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = l1_size_pre) by lia.
  assert (Hloop_end : output_l_2 = common_values input_l1 input_l2).
  {
    unfold common_first_loop in H21.
    destruct H21 as [Hrange Hloop].
    rewrite Hi in Hloop.
    rewrite (sublist_self input_l1 l1_size_pre) in Hloop by exact H9.
    exact Hloop.
  }
  assert (Haux_in : forall seen rest x,
    NoDup seen ->
    (forall y, In y seen -> In y input_l2) ->
    In x (common_values_aux seen rest input_l2) <-> In x seen \/ (In x rest /\ In x input_l2)).
  {
    intros seen rest.
    revert seen.
    induction rest as [| a rest IH]; intros seen x Hnodup Hseen; simpl.
    - split.
      + intro Hin. left. exact Hin.
      + intros [Hin | [Hin _]].
        * exact Hin.
        * contradiction.
    - destruct (in_dec Z.eq_dec a seen) as [Ha_seen | Ha_not_seen].
      + rewrite IH by assumption.
        split.
        * intros [Hin | [Hin_rest Hin_l2]].
          -- left. exact Hin.
          -- right. split.
             ++ right. exact Hin_rest.
             ++ exact Hin_l2.
        * intros [Hin | [Hin_rest Hin_l2]].
          -- left. exact Hin.
          -- destruct Hin_rest as [Hx | Hin_rest].
             ++ subst. left. exact Ha_seen.
             ++ right. split; assumption.
      + destruct (in_dec Z.eq_dec a input_l2) as [Ha_l2 | Ha_not_l2].
        * assert (Hnodup' : NoDup (seen ++ [a])).
          {
            apply NoDup_app.
            -- exact Hnodup.
            -- constructor.
               ++ intro Hin. contradiction.
               ++ constructor.
            -- intros y Hy1 Hy2.
               simpl in Hy2.
               destruct Hy2 as [Hy2 | Hy2].
               ++ subst y. exact (Ha_not_seen Hy1).
               ++ contradiction.
          }
          assert (Hseen' : forall y, In y (seen ++ [a]) -> In y input_l2).
          {
            intros y Hy.
            apply in_app_or in Hy.
            destruct Hy as [Hy | Hy].
            -- apply Hseen. exact Hy.
            -- simpl in Hy.
               destruct Hy as [Hy | Hy].
               ++ subst y. exact Ha_l2.
               ++ contradiction.
          }
          rewrite IH with (seen := seen ++ [a]) (x := x) by assumption.
          split.
	          -- intros [Hin | [Hin_rest Hin_l2]].
	             ++ apply in_app_or in Hin.
	                destruct Hin as [Hin_seen | Hin_last].
	                ** left. exact Hin_seen.
	                ** simpl in Hin_last.
	                   destruct Hin_last as [Hx | Hx].
	                   --- right. split.
	                       { left. exact Hx. }
	                       { subst x. exact Ha_l2. }
	                   --- contradiction.
             ++ right. split.
                ** right. exact Hin_rest.
                ** exact Hin_l2.
          -- intros [Hin_seen | [Hin_rest Hin_l2]].
             ++ left. apply in_or_app. left. exact Hin_seen.
             ++ destruct Hin_rest as [Hx | Hin_rest].
                ** left. apply in_or_app. right. simpl. left. exact Hx.
                ** right. split; assumption.
        * rewrite IH by assumption.
          split.
          -- intros [Hin | [Hin_rest Hin_l2]].
             ++ left. exact Hin.
             ++ right. split.
                ** right. exact Hin_rest.
                ** exact Hin_l2.
          -- intros [Hin | [Hin_rest Hin_l2]].
             ++ left. exact Hin.
             ++ destruct Hin_rest as [Hx | Hin_rest].
                ** subst. contradiction.
                ** right. split; assumption.
  }
  assert (Haux_nodup : forall seen rest,
    NoDup seen ->
    (forall y, In y seen -> In y input_l2) ->
    NoDup (common_values_aux seen rest input_l2)).
  {
    intros seen rest.
    revert seen.
    induction rest as [| a rest IH]; intros seen Hnodup Hseen; simpl.
    - exact Hnodup.
    - destruct (in_dec Z.eq_dec a seen) as [Ha_seen | Ha_not_seen].
      + apply IH; assumption.
      + destruct (in_dec Z.eq_dec a input_l2) as [Ha_l2 | Ha_not_l2].
        * assert (Hnodup' : NoDup (seen ++ [a])).
          {
            apply NoDup_app.
            -- exact Hnodup.
            -- constructor.
               ++ intro Hin. contradiction.
               ++ constructor.
            -- intros y Hy1 Hy2.
               simpl in Hy2.
               destruct Hy2 as [Hy2 | Hy2].
               ++ subst y. exact (Ha_not_seen Hy1).
               ++ contradiction.
          }
          assert (Hseen' : forall y, In y (seen ++ [a]) -> In y input_l2).
          {
            intros y Hy.
            apply in_app_or in Hy.
            destruct Hy as [Hy | Hy].
            -- apply Hseen. exact Hy.
            -- simpl in Hy.
               destruct Hy as [Hy | Hy].
               ++ subst y. exact Ha_l2.
               ++ contradiction.
          }
          apply IH; assumption.
        * apply IH; assumption.
  }
  assert (Hseen_nil : forall y, In y (@nil Z) -> In y input_l2).
  {
    intros y Hy. contradiction.
  }
  assert (Hcommon_in : forall x, In x (common_values input_l1 input_l2) <-> In x input_l1 /\ In x input_l2).
  {
    intro x.
    unfold common_values.
    pose proof (Haux_in [] input_l1 x) as Hspec.
    specialize (Hspec (NoDup_nil _) Hseen_nil).
    simpl in Hspec.
    tauto.
  }
  assert (Hcommon_nodup : NoDup (common_values input_l1 input_l2)).
  {
    unfold common_values.
    apply Haux_nodup.
    - constructor.
    - exact Hseen_nil.
  }
  assert (Hsorted : Sorted Z.le sorted_l).
  {
    unfold sorted_int_list_by in H2.
    simpl in H2.
    exact H2.
  }
  assert (Hsorted_in : forall x, In x sorted_l <-> In x input_l1 /\ In x input_l2).
  {
    intro x.
    split.
    - intro Hin.
      pose proof (Permutation_in (l:=sorted_l) (l':=output_l_2) x (Permutation_sym H3) Hin) as Hin'.
      rewrite Hloop_end in Hin'.
      apply Hcommon_in in Hin'.
      exact Hin'.
    - intro Hin.
      apply (Permutation_in (l:=output_l_2) (l':=sorted_l) x H3).
      rewrite Hloop_end.
      apply Hcommon_in.
      exact Hin.
  }
  assert (Hsorted_nodup : NoDup sorted_l).
  {
    eapply Permutation_NoDup.
    - exact H3.
    - rewrite Hloop_end.
      exact Hcommon_nodup.
  }
  sep_apply (IntArray.seg_to_full l2_pre 0 l2_size_pre input_l2).
  replace (l2_pre + 0 * sizeof ( INT )) with l2_pre by lia.
  rewrite Z.sub_0_r.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.full l2_pre l2_size_pre input_l2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full data_2 l1_size_pre sorted_full_l).
  - split_pures.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H18.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold problem_58_spec.
      split.
      * intro x.
        apply Hsorted_in.
      * split.
        -- exact Hsorted.
        -- exact Hsorted_nodup.
Qed.
