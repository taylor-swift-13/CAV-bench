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
From SimpleC.EE.CAV.verify_20260619_13530119074_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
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
  Exists nil l.
  rewrite (IntArray.seg_empty a_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; simpl; try lia; auto.
    unfold list_not_contains.
    simpl.
    tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H3. rewrite <- H7. exact H0. }
  destruct l2_2 as [| a rest].
  { rewrite Zlength_app, Zlength_nil in Hlt. lia. }
  rewrite Z.sub_diag in H; simpl in H; subst x_pre.
  sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre l1_2 (a :: rest)).
  - dump_pre_spatial; lia.
  - Exists l1_2 rest.
    split_pure_spatial.
    + rewrite H3.
      cancel.
    + split_pures; dump_pre_spatial; try lia.
      simpl; rewrite H3; reflexivity.
Qed. 

Lemma proof_of_contains_entail_wit_3 : contains_entail_wit_3.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H3. rewrite <- H7. exact H0. }
  destruct l2_2 as [| a rest].
  { rewrite Zlength_app, Zlength_nil in Hlt. lia. }
  rewrite Z.sub_diag in H; simpl in H.
  sep_apply_l_atomic (IntArray.seg_split_to_seg a_pre i (i + 1) n_pre (a :: rest)).
  - dump_pre_spatial; lia.
  - assert (Hrest_len : Zlength rest = n_pre - i - 1).
    { rewrite H3 in H7. rewrite Zlength_app, Zlength_cons in H7. lia. }
    replace (i + 1 - i) with 1 by lia.
    rewrite sublist_cons1 by lia.
    change (sublist 0 (1 - 1) rest) with (@nil Z).
    rewrite sublist_cons2 by (rewrite ?Zlength_cons; lia).
    replace (1 - 1) with 0 by lia.
    replace (n_pre - i - 1) with (Zlength rest) by lia.
    rewrite sublist_self by reflexivity.
    sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i (i + 1) l1_2 (a :: nil)).
    + dump_pre_spatial; lia.
    + Exists (l1_2 ++ a :: nil) rest.
      split_pure_spatial.
      * cancel (IntArray.seg a_pre 0 (i + 1) (l1_2 ++ a :: nil)).
        cancel (IntArray.seg a_pre (i + 1) n_pre rest).
      * split_pures; dump_pre_spatial; try lia.
        -- rewrite H3.
           rewrite <- app_assoc.
           reflexivity.
        -- rewrite Zlength_app, Zlength_cons, Zlength_nil.
           lia.
        -- unfold list_not_contains in *.
           rewrite in_app_iff.
           simpl.
           tauto.
Qed. 

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre l1 l2).
  - dump_pre_spatial; lia.
  - split_pure_spatial.
    + rewrite H2.
      cancel (IntArray.seg a_pre 0 n_pre (l1 ++ l2)).
    + split_pures; dump_pre_spatial; try lia.
      subst i.
      assert (Hnil : Zlength l2 = 0).
      { rewrite H2 in H6. rewrite Zlength_app in H6. lia. }
      apply Zlength_nil_inv in Hnil.
      subst l2.
      rewrite app_nil_r in H2.
      subst l.
      assumption.
Qed. 

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    unfold list_contains.
    rewrite H.
    apply in_or_app.
    right.
    simpl; auto.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 numbers_size_pre).
  Exists nil nil.
  rewrite (IntArray.seg_empty retval_3 0 0).
  rewrite (IntArray.seg_empty retval_4 0 0).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg retval_4 0 numbers_size_pre).
    cancel (IntArray.undef_seg retval_3 0 numbers_size_pre).
    cancel (IntArray.undef_full retval_2 numbers_size_pre).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption;
      try (rewrite Zlength_nil; reflexivity).
    unfold remove_duplicates_first_loop, seen_values, duplicate_values.
    change (sublist 0 0 input_l) with (@nil Z).
    simpl.
    repeat split; auto; lia.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_6_1 : p026_remove_duplicates_entail_wit_6_1.
Proof.
  pre_process.
  assert (Hstep :
    forall l seen dup x,
      (forall y, In y dup -> In y seen) ->
      In x (seen_values_aux seen l) ->
      ~ In x (duplicate_values seen dup l) ->
      seen_values_aux seen (l ++ x :: nil) = seen_values_aux seen l /\
      duplicate_values seen dup (l ++ x :: nil) =
        duplicate_values seen dup l ++ x :: nil).
  {
    intros l0.
    induction l0 as [| a0 l0 IH]; intros seen dup x Hsub Hseen Hnot; simpl in *.
    - destruct (in_dec Z.eq_dec x seen) as [Hxseen | Hxseen]; [| contradiction].
      split.
      + destruct (in_dec Z.eq_dec x seen); [reflexivity | contradiction].
      + destruct (in_dec Z.eq_dec x dup) as [Hxdup | Hxdup]; [contradiction |].
        destruct (in_dec Z.eq_dec x seen); [reflexivity | contradiction].
    - destruct (in_dec Z.eq_dec a0 dup) as [Hadup | Hadup].
      + assert (Ha_seen : In a0 seen) by (apply Hsub; exact Hadup).
        destruct (in_dec Z.eq_dec a0 seen) as [_ | Hnot_seen]; [| contradiction].
        apply IH; auto.
      + destruct (in_dec Z.eq_dec a0 seen) as [Haseen | Haseen].
        * apply IH; [| exact Hseen | exact Hnot].
          intros y Hy.
          apply in_app_or in Hy as [Hy | [Hy | []]]; subst; auto.
        * apply IH; [| exact Hseen | exact Hnot].
          intros y Hy.
          apply in_or_app; left.
          apply Hsub; exact Hy.
  }
  assert (Hloop_next :
    remove_duplicates_first_loop input_l (i + 1) has1_l_2
      (has2_l_2 ++ Znth i input_l 0 :: nil)).
  {
    match goal with
    | Hloop : remove_duplicates_first_loop input_l i has1_l_2 has2_l_2 |- _ =>
        unfold remove_duplicates_first_loop in Hloop |- *;
        destruct Hloop as [Hi_range [Hhas1 Hhas2]]
    end.
    assert (Hsub :
      sublist 0 (i + 1) input_l =
      sublist 0 i input_l ++ Znth i input_l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    rewrite Hsub.
    destruct (Hstep (sublist 0 i input_l) nil nil (Znth i input_l 0))
      as [Hs Hd]; simpl; auto.
    - match goal with
      | Hc : list_contains (Znth i input_l 0) has1_l_2 |- _ =>
          unfold list_contains in Hc; rewrite Hhas1 in Hc; exact Hc
      end.
    - match goal with
      | Hn : list_not_contains (Znth i input_l 0) has2_l_2 |- _ =>
          unfold list_not_contains in Hn; rewrite Hhas2 in Hn; exact Hn
      end.
    - repeat split; try lia.
      + rewrite Hhas1.
        unfold seen_values.
        symmetry; exact Hs.
      + rewrite Hhas2.
        symmetry; exact Hd.
  }
  Exists (has2_l_2 ++ Znth i input_l 0 :: nil) has1_l_2.
  split_pure_spatial.
  - cancel.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.undef_full data numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.seg has2 0 (has2_size + 1)
              (has2_l_2 ++ Znth i input_l 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    exact Hloop_next.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_6_2 : p026_remove_duplicates_entail_wit_6_2.
Proof.
  pre_process.
  assert (Hstep :
    forall l seen dup x,
      (forall y, In y dup -> In y seen) ->
      ~ In x (seen_values_aux seen l) ->
      ~ In x (duplicate_values seen dup l) ->
      seen_values_aux seen (l ++ x :: nil) =
        seen_values_aux seen l ++ x :: nil /\
      duplicate_values seen dup (l ++ x :: nil) =
        duplicate_values seen dup l).
  {
    intros l0.
    induction l0 as [| a0 l0 IH]; intros seen dup x Hsub Hnseen Hndup; simpl in *.
    - destruct (in_dec Z.eq_dec x seen) as [Hxseen | Hxseen]; [contradiction |].
      split.
      + destruct (in_dec Z.eq_dec x seen); [contradiction | reflexivity].
      + destruct (in_dec Z.eq_dec x dup) as [Hxdup | Hxdup].
        * assert (Hxseen' : In x seen) by (apply Hsub; exact Hxdup).
          contradiction.
        * destruct (in_dec Z.eq_dec x seen); [contradiction | reflexivity].
    - destruct (in_dec Z.eq_dec a0 dup) as [Hadup | Hadup].
      + assert (Ha_seen : In a0 seen) by (apply Hsub; exact Hadup).
        destruct (in_dec Z.eq_dec a0 seen) as [_ | Hnot_seen]; [| contradiction].
        apply IH; assumption.
      + destruct (in_dec Z.eq_dec a0 seen) as [Haseen | Haseen].
        * apply IH.
          -- intros y Hy.
             apply in_app_or in Hy as [Hy | [Hy | []]]; subst; auto.
          -- assumption.
          -- assumption.
        * apply IH.
          -- intros y Hy.
             apply in_or_app; left.
             apply Hsub; exact Hy.
          -- intro Hx.
             apply Hnseen; exact Hx.
          -- assumption.
  }
  assert (Hloop_next :
    remove_duplicates_first_loop input_l (i + 1)
      (has1_l_2 ++ Znth i input_l 0 :: nil) has2_l_2).
  {
    match goal with
    | Hloop : remove_duplicates_first_loop input_l i has1_l_2 has2_l_2 |- _ =>
        unfold remove_duplicates_first_loop in Hloop |- *;
        destruct Hloop as [Hi_range [Hhas1 Hhas2]]
    end.
    assert (Hsub :
      sublist 0 (i + 1) input_l =
      sublist 0 i input_l ++ Znth i input_l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    rewrite Hsub.
    destruct (Hstep (sublist 0 i input_l) nil nil (Znth i input_l 0))
      as [Hs Hd]; simpl; auto.
    - match goal with
      | Hn : list_not_contains (Znth i input_l 0) has1_l_2 |- _ =>
          unfold list_not_contains in Hn; rewrite Hhas1 in Hn; exact Hn
      end.
    - match goal with
      | Hn : list_not_contains (Znth i input_l 0) has2_l_2 |- _ =>
          unfold list_not_contains in Hn; rewrite Hhas2 in Hn; exact Hn
      end.
    - repeat split; try lia.
      + rewrite Hhas1.
        unfold seen_values.
        symmetry; exact Hs.
      + rewrite Hhas2.
        symmetry; exact Hd.
  }
  Exists has2_l_2 (has1_l_2 ++ Znth i input_l 0 :: nil).
  split_pure_spatial.
  - cancel.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.undef_full data numbers_size_pre).
    cancel (IntArray.seg has1 0 (has1_size + 1)
              (has1_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg has1 (has1_size + 1) numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
  - split_pures; dump_pre_spatial; try lia;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    exact Hloop_next.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_6_3 : p026_remove_duplicates_entail_wit_6_3.
Proof.
  pre_process.
  assert (Hstep :
    forall l seen dup x,
      (forall y, In y dup -> In y seen) ->
      In x (duplicate_values seen dup l) ->
      seen_values_aux seen (l ++ x :: nil) = seen_values_aux seen l /\
      duplicate_values seen dup (l ++ x :: nil) =
        duplicate_values seen dup l).
  {
    intros l0.
    induction l0 as [| a0 l0 IH]; intros seen dup x Hsub Hdup; simpl in *.
    - destruct (in_dec Z.eq_dec x dup) as [_ | Hnot]; [| contradiction].
      split.
      + destruct (in_dec Z.eq_dec x seen) as [_ | Hxnot].
        * reflexivity.
        * assert (Hxseen : In x seen) by (apply Hsub; assumption).
          contradiction.
      + destruct (in_dec Z.eq_dec x dup); [reflexivity | contradiction].
    - destruct (in_dec Z.eq_dec a0 dup) as [Hadup | Hadup].
      + assert (Ha_seen : In a0 seen) by (apply Hsub; exact Hadup).
        destruct (in_dec Z.eq_dec a0 seen) as [_ | Hnot_seen]; [| contradiction].
        apply IH; assumption.
      + destruct (in_dec Z.eq_dec a0 seen) as [Haseen | Haseen].
        * apply IH.
          -- intros y Hy.
             apply in_app_or in Hy as [Hy | [Hy | []]]; subst; auto.
          -- exact Hdup.
        * apply IH.
          -- intros y Hy.
             apply in_or_app; left.
             apply Hsub; exact Hy.
          -- exact Hdup.
  }
  assert (Hloop_next :
    remove_duplicates_first_loop input_l (i + 1) has1_l_2 has2_l_2).
  {
    match goal with
    | Hloop : remove_duplicates_first_loop input_l i has1_l_2 has2_l_2 |- _ =>
        unfold remove_duplicates_first_loop in Hloop |- *;
        destruct Hloop as [Hi_range [Hhas1 Hhas2]]
    end.
    assert (Hsub :
      sublist 0 (i + 1) input_l =
      sublist 0 i input_l ++ Znth i input_l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    rewrite Hsub.
    destruct (Hstep (sublist 0 i input_l) nil nil (Znth i input_l 0))
      as [Hs Hd]; simpl; auto.
    - match goal with
      | Hc : list_contains (Znth i input_l 0) has2_l_2 |- _ =>
          unfold list_contains in Hc; rewrite Hhas2 in Hc; exact Hc
      end.
    - repeat split; try lia.
      + rewrite Hhas1.
        unfold seen_values.
        symmetry; exact Hs.
      + rewrite Hhas2.
        symmetry; exact Hd.
  }
  Exists has2_l_2 has1_l_2.
  split_pure_spatial.
  - cancel.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.undef_full data numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
  - split_pures; dump_pre_spatial; try lia.
    exact Hloop_next.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_7 : p026_remove_duplicates_entail_wit_7.
Proof.
  pre_process.
  assert (Hi_eq : i = numbers_size_pre) by lia.
  subst i.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg data numbers_size_pre).
  Exists has2_l_2 has1_l_2 nil.
  rewrite (IntArray.seg_empty data 0 0).
  split_pure_spatial.
  - cancel.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.undef_seg data 0 numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
  - split_pures; dump_pre_spatial; try lia; try (rewrite Zlength_nil; reflexivity).
    + match goal with
      | Hloop : remove_duplicates_first_loop input_l numbers_size_pre has1_l_2 has2_l_2 |- _ =>
          exact Hloop
      end.
    + unfold remove_duplicates_second_loop.
      change (sublist 0 0 input_l) with (@nil Z).
      simpl.
      repeat split; try reflexivity; lia.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_8_1 : p026_remove_duplicates_entail_wit_8_1.
Proof.
  pre_process.
  assert (Hloop_next :
    remove_duplicates_second_loop input_l has2_l_2 (i + 1)
      (output_l_2 ++ Znth i input_l 0 :: nil)).
  {
    match goal with
    | Hloop : remove_duplicates_second_loop input_l has2_l_2 i output_l_2 |- _ =>
        unfold remove_duplicates_second_loop in Hloop |- *;
        destruct Hloop as [Hi_range Hout]
    end.
    assert (Hsub :
      sublist 0 (i + 1) input_l =
      sublist 0 i input_l ++ Znth i input_l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    rewrite Hsub.
    repeat split; try lia.
    rewrite Hout.
    assert (Hfilter :
      forall l x,
        ~ In x has2_l_2 ->
        filter_not_in has2_l_2 (l ++ x :: nil) =
          filter_not_in has2_l_2 l ++ x :: nil).
    {
      induction l as [| a0 rest IH]; intros x Hnot; simpl.
      - destruct (in_dec Z.eq_dec x has2_l_2); [contradiction | reflexivity].
      - destruct (in_dec Z.eq_dec a0 has2_l_2); simpl; rewrite IH; auto.
    }
    rewrite Hfilter.
    - reflexivity.
    - match goal with
      | Hn : list_not_contains (Znth i input_l 0) has2_l_2 |- _ =>
          unfold list_not_contains in Hn; exact Hn
      end.
  }
  Exists has2_l_2 has1_l_2 (output_l_2 ++ Znth i input_l 0 :: nil).
  split_pure_spatial.
  - cancel.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.seg data 0 (output_size + 1)
              (output_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
  - split_pures; dump_pre_spatial; try lia;
      try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    + match goal with
      | Hloop : remove_duplicates_first_loop input_l numbers_size_pre has1_l_2 has2_l_2 |- _ =>
          exact Hloop
      end.
    + exact Hloop_next.
Qed. 

Lemma proof_of_p026_remove_duplicates_entail_wit_8_2 : p026_remove_duplicates_entail_wit_8_2.
Proof.
  pre_process.
  assert (Hloop_next :
    remove_duplicates_second_loop input_l has2_l_2 (i + 1) output_l_2).
  {
    match goal with
    | Hloop : remove_duplicates_second_loop input_l has2_l_2 i output_l_2 |- _ =>
        unfold remove_duplicates_second_loop in Hloop |- *;
        destruct Hloop as [Hi_range Hout]
    end.
    assert (Hsub :
      sublist 0 (i + 1) input_l =
      sublist 0 i input_l ++ Znth i input_l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    rewrite Hsub.
    repeat split; try lia.
    rewrite Hout.
    assert (Hfilter :
      forall l x,
        In x has2_l_2 ->
        filter_not_in has2_l_2 (l ++ x :: nil) =
          filter_not_in has2_l_2 l).
    {
      induction l as [| a0 rest IH]; intros x Hin; simpl.
      - destruct (in_dec Z.eq_dec x has2_l_2); [reflexivity | contradiction].
      - destruct (in_dec Z.eq_dec a0 has2_l_2); simpl; rewrite IH; auto.
    }
    rewrite Hfilter.
    - reflexivity.
    - match goal with
      | Hc : list_contains (Znth i input_l 0) has2_l_2 |- _ =>
          unfold list_contains in Hc; exact Hc
      end.
  }
  Exists has2_l_2 has1_l_2 output_l_2.
  split_pure_spatial.
  - cancel.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size numbers_size_pre).
    cancel (IntArray.seg has1 0 has1_size has1_l_2).
    cancel (IntArray.undef_seg has1 has1_size numbers_size_pre).
    cancel (IntArray.seg has2 0 has2_size has2_l_2).
  - split_pures; dump_pre_spatial; try lia.
    + match goal with
      | Hloop : remove_duplicates_first_loop input_l numbers_size_pre has1_l_2 has2_l_2 |- _ =>
          exact Hloop
      end.
    + exact Hloop_next.
Qed. 

Lemma proof_of_p026_remove_duplicates_return_wit_1 : p026_remove_duplicates_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq : i = numbers_size_pre) by lia.
  subst i.
  Exists data_2 output_l_2 output_size_2.
  split_pure_spatial.
  - cancel.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.seg data_2 0 output_size_2 output_l_2).
  - split_pures; dump_pre_spatial; try lia.
Admitted. 

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_11_pure : p026_remove_duplicates_partial_solve_wit_11_pure.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_13_pure : p026_remove_duplicates_partial_solve_wit_13_pure.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p026_remove_duplicates_partial_solve_wit_14_pure : p026_remove_duplicates_partial_solve_wit_14_pure.
Proof.
  pre_process.
Qed. 
