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
From SimpleC.EE.CAV.verify_20260630_18383727446_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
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
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
    rewrite Zsublist_nil by lia.
    split; [lia |].
    split.
    + left; split; [lia | intros ? []].
    + left; split; [lia | intros ? []].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    set (x := Znth i_v input_l 0) in *.
    assert (Hilen : i_v < Zlength input_l) by lia.
    assert (Hsub : sublist 0 (i_v + 1) input_l = sublist 0 i_v input_l ++ x :: nil).
    { subst x.
      rewrite (sublist_split 0 (i_v + 1) i_v input_l) by lia.
      rewrite (sublist_single 0 i_v input_l) by lia.
      reflexivity. }
    match goal with
    | Hpre : largest_smallest_prefix i_v input_l maxneg_v minpos_v |- _ =>
        unfold largest_smallest_prefix in Hpre; destruct Hpre as [Hrange [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    split; [lia | split].
    + rewrite Hsub.
      unfold largest_negative_state in *.
      destruct Hneg as [[Hmax Hnone] | [Hmax [Hin Hall]]].
      * left; split; [assumption |].
        intros y Hy Hyneg.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hnone y); assumption | lia].
      * right; split; [assumption | split].
        -- rewrite in_app_iff; left; assumption.
        -- intros y Hy Hyneg.
           rewrite in_app_iff in Hy; simpl in Hy.
           destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
    + rewrite Hsub.
      unfold smallest_positive_state in *.
      right; split; [lia | split].
      * rewrite in_app_iff; simpl; auto.
      * intros y Hy Hypos.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [| lia].
        destruct Hpos as [[Hmin Hnone] | [Hmin [Hin Hall]]].
        -- exfalso; apply (Hnone y); assumption.
        -- lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    set (x := Znth i_v input_l 0) in *.
    assert (Hilen : i_v < Zlength input_l) by lia.
    assert (Hsub : sublist 0 (i_v + 1) input_l = sublist 0 i_v input_l ++ x :: nil).
    { subst x.
      rewrite (sublist_split 0 (i_v + 1) i_v input_l) by lia.
      rewrite (sublist_single 0 i_v input_l) by lia.
      reflexivity. }
    match goal with
    | Hpre : largest_smallest_prefix i_v input_l maxneg_v minpos_v |- _ =>
        unfold largest_smallest_prefix in Hpre; destruct Hpre as [Hrange [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    split; [lia | split].
    + rewrite Hsub.
      unfold largest_negative_state in *.
      destruct Hneg as [[Hmax Hnone] | [Hmax [Hin Hall]]].
      * left; split; [assumption |].
        intros y Hy Hyneg.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hnone y); assumption | lia].
      * right; split; [assumption | split].
        -- rewrite in_app_iff; left; assumption.
        -- intros y Hy Hyneg.
           rewrite in_app_iff in Hy; simpl in Hy.
           destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
    + rewrite Hsub.
      unfold smallest_positive_state in *.
      destruct Hpos as [[Hmin Hnone] | [Hmin [Hin Hall]]]; [lia |].
      right; split; [lia | split].
      * rewrite in_app_iff; simpl; auto.
      * intros y Hy Hypos.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [specialize (Hall y Hy Hypos); lia | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    set (x := Znth i_v input_l 0) in *.
    assert (Hilen : i_v < Zlength input_l) by lia.
    assert (Hsub : sublist 0 (i_v + 1) input_l = sublist 0 i_v input_l ++ x :: nil).
    { subst x.
      rewrite (sublist_split 0 (i_v + 1) i_v input_l) by lia.
      rewrite (sublist_single 0 i_v input_l) by lia.
      reflexivity. }
    match goal with
    | Hpre : largest_smallest_prefix i_v input_l maxneg_v minpos_v |- _ =>
        unfold largest_smallest_prefix in Hpre; destruct Hpre as [Hrange [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    split; [lia | split].
    + rewrite Hsub.
      unfold largest_negative_state in *.
      destruct Hneg as [[Hmax Hnone] | [Hmax [Hin Hall]]]; [| lia].
      right; split; [lia | split].
      * rewrite in_app_iff; simpl; auto.
      * intros y Hy Hyneg.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [exfalso; apply (Hnone y); assumption | lia].
    + rewrite Hsub.
      unfold smallest_positive_state in *.
      destruct Hpos as [[Hmin Hnone] | [Hmin [Hin Hall]]].
      * left; split; [assumption |].
        intros y Hy Hypos.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hnone y); assumption | lia].
      * right; split; [assumption | split].
        -- rewrite in_app_iff; left; assumption.
        -- intros y Hy Hypos.
           rewrite in_app_iff in Hy; simpl in Hy.
           destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    set (x := Znth i_v input_l 0) in *.
    assert (Hilen : i_v < Zlength input_l) by lia.
    assert (Hsub : sublist 0 (i_v + 1) input_l = sublist 0 i_v input_l ++ x :: nil).
    { subst x.
      rewrite (sublist_split 0 (i_v + 1) i_v input_l) by lia.
      rewrite (sublist_single 0 i_v input_l) by lia.
      reflexivity. }
    match goal with
    | Hpre : largest_smallest_prefix i_v input_l maxneg_v minpos_v |- _ =>
        unfold largest_smallest_prefix in Hpre; destruct Hpre as [Hrange [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    split; [lia | split].
    + rewrite Hsub.
      unfold largest_negative_state in *.
      destruct Hneg as [[Hmax Hnone] | [Hmax [Hin Hall]]]; [lia |].
      right; split; [lia | split].
      * rewrite in_app_iff; simpl; auto.
      * intros y Hy Hyneg.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [specialize (Hall y Hy Hyneg); lia | lia].
    + rewrite Hsub.
      unfold smallest_positive_state in *.
      destruct Hpos as [[Hmin Hnone] | [Hmin [Hin Hall]]].
      * left; split; [assumption |].
        intros y Hy Hypos.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hnone y); assumption | lia].
      * right; split; [assumption | split].
        -- rewrite in_app_iff; left; assumption.
        -- intros y Hy Hypos.
           rewrite in_app_iff in Hy; simpl in Hy.
           destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    set (x := Znth i_v input_l 0) in *.
    assert (Hilen : i_v < Zlength input_l) by lia.
    assert (Hsub : sublist 0 (i_v + 1) input_l = sublist 0 i_v input_l ++ x :: nil).
    { subst x.
      rewrite (sublist_split 0 (i_v + 1) i_v input_l) by lia.
      rewrite (sublist_single 0 i_v input_l) by lia.
      reflexivity. }
    match goal with
    | Hpre : largest_smallest_prefix i_v input_l maxneg_v minpos_v |- _ =>
        unfold largest_smallest_prefix in Hpre; destruct Hpre as [Hrange [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    split; [lia | split].
    + rewrite Hsub.
      unfold largest_negative_state in *.
      destruct Hneg as [[Hmax Hnone] | [Hmax [Hin Hall]]].
      * left; split; [assumption |].
        intros y Hy Hyneg.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hnone y); assumption | lia].
      * right; split; [assumption | split].
        -- rewrite in_app_iff; left; assumption.
        -- intros y Hy Hyneg.
           rewrite in_app_iff in Hy; simpl in Hy.
           destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
    + rewrite Hsub.
      unfold smallest_positive_state in *.
      destruct Hpos as [[Hmin Hnone] | [Hmin [Hin Hall]]].
      * left; split; [assumption |].
        intros y Hy Hypos.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hnone y); assumption | lia].
      * right; split; [assumption | split].
        -- rewrite in_app_iff; left; assumption.
        -- intros y Hy Hypos.
           rewrite in_app_iff in Hy; simpl in Hy.
           destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    set (x := Znth i_v input_l 0) in *.
    assert (Hilen : i_v < Zlength input_l) by lia.
    assert (Hsub : sublist 0 (i_v + 1) input_l = sublist 0 i_v input_l ++ x :: nil).
    { subst x.
      rewrite (sublist_split 0 (i_v + 1) i_v input_l) by lia.
      rewrite (sublist_single 0 i_v input_l) by lia.
      reflexivity. }
    match goal with
    | Hpre : largest_smallest_prefix i_v input_l maxneg_v minpos_v |- _ =>
        unfold largest_smallest_prefix in Hpre; destruct Hpre as [Hrange [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    split; [lia | split].
    + rewrite Hsub.
      unfold largest_negative_state in *.
      destruct Hneg as [[Hmax Hnone] | [Hmax [Hin Hall]]]; [lia |].
      right; split; [assumption | split].
      * rewrite in_app_iff; left; assumption.
      * intros y Hy Hyneg.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
    + rewrite Hsub.
      unfold smallest_positive_state in *.
      destruct Hpos as [[Hmin Hnone] | [Hmin [Hin Hall]]].
      * left; split; [assumption |].
        intros y Hy Hypos.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hnone y); assumption | lia].
      * right; split; [assumption | split].
        -- rewrite in_app_iff; left; assumption.
        -- intros y Hy Hypos.
           rewrite in_app_iff in Hy; simpl in Hy.
           destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    set (x := Znth i_v input_l 0) in *.
    assert (Hilen : i_v < Zlength input_l) by lia.
    assert (Hsub : sublist 0 (i_v + 1) input_l = sublist 0 i_v input_l ++ x :: nil).
    { subst x.
      rewrite (sublist_split 0 (i_v + 1) i_v input_l) by lia.
      rewrite (sublist_single 0 i_v input_l) by lia.
      reflexivity. }
    match goal with
    | Hpre : largest_smallest_prefix i_v input_l maxneg_v minpos_v |- _ =>
        unfold largest_smallest_prefix in Hpre; destruct Hpre as [Hrange [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    split; [lia | split].
    + rewrite Hsub.
      unfold largest_negative_state in *.
      destruct Hneg as [[Hmax Hnone] | [Hmax [Hin Hall]]].
      * left; split; [assumption |].
        intros y Hy Hyneg.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hnone y); assumption | lia].
      * right; split; [assumption | split].
        -- rewrite in_app_iff; left; assumption.
        -- intros y Hy Hyneg.
           rewrite in_app_iff in Hy; simpl in Hy.
           destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
    + rewrite Hsub.
      unfold smallest_positive_state in *.
      destruct Hpos as [[Hmin Hnone] | [Hmin [Hin Hall]]]; [lia |].
      right; split; [assumption | split].
      * rewrite in_app_iff; left; assumption.
      * intros y Hy Hypos.
        rewrite in_app_iff in Hy; simpl in Hy.
        destruct Hy as [Hy | [Hy | []]]; subst; [apply (Hall y); assumption | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_3 : p136_largest_smallest_integers_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    replace lst_size_v with i_v by lia.
    assumption.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_4 : p136_largest_smallest_integers_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_single retval_2 1 minpos_v).
    sep_apply_l_atomic (IntArray.seg_single retval_2 0 maxneg_v).
    sep_apply_l_atomic (IntArray.seg_merge_to_full retval_2 0 1 2 (maxneg_v :: nil) (minpos_v :: nil)).
    + dump_pre_spatial; lia.
    + simpl.
      replace (retval_2 + 0 * sizeof(INT)) with retval_2 by lia.
      replace (retval_2 + 0) with retval_2 by lia.
      cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_5 : p136_largest_smallest_integers_entail_wit_5.
Proof.
  pre_process.
  Exists (maxneg_v :: minpos_v :: nil) 2.
  split_pure_spatial.
  - cancel ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v).
    cancel ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2).
    cancel (IntArray.full lst_v lst_size_v input_l).
    cancel (IntArray.full data_v 2 (maxneg_v :: minpos_v :: nil)).
  - split_pures; dump_pre_spatial; auto; try lia.
    unfold problem_136_spec.
      exists maxneg_v, minpos_v.
      split; [reflexivity |].
      assert (Hfinal : largest_smallest_prefix (Zlength input_l) input_l maxneg_v minpos_v).
      { replace (Zlength input_l) with lst_size_v by lia; assumption. }
      split; [assumption |].
      unfold largest_smallest_prefix in Hfinal.
      destruct Hfinal as [_ [Hneg Hpos]].
      rewrite (sublist_self input_l (Zlength input_l)) in Hneg by reflexivity.
      rewrite (sublist_self input_l (Zlength input_l)) in Hpos by reflexivity.
      split.
      * unfold neg_option_of_value, is_largest_negative.
        destruct Hneg as [[Hmax Hnone] | [Hmax [Hin Hall]]].
        -- rewrite Hmax. simpl. assumption.
        -- replace (maxneg_v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
           simpl. tauto.
      * unfold pos_option_of_value, is_smallest_positive.
        destruct Hpos as [[Hmin Hnone] | [Hmin [Hin Hall]]].
        -- rewrite Hmin. simpl. assumption.
        -- replace (minpos_v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
           simpl. tauto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2 output_size_2 data_v.
  subst lst_v lst_size_v.
  split_pure_spatial.
  - cancel ((&((out_v)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_v).
    cancel ((&((out_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel (IntArray.full data_v output_size_2 output_l_2).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.
