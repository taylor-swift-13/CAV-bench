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
From SimpleC.EE.CAV.verify_20260618_20252022419_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p136_largest_smallest_integers.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Local Open Scope sac.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 :
  p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
    change (sublist 0 0 input_l) with (@nil Z).
    repeat split; try lia.
    * left. split.
      { reflexivity. }
      intros x Hin. inversion Hin.
    * left. split.
      { reflexivity. }
      intros x Hin. inversion Hin.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 :
  p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix: largest_smallest_prefix i input_l maxneg minpos |- _ =>
        unfold largest_smallest_prefix in Hprefix
    end.
    match goal with
    | Hprefix: 0 <= i <= Zlength input_l /\ _ /\ _ |- _ =>
        destruct Hprefix as [Hi [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    unfold largest_negative_state, smallest_positive_state in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    repeat split; try lia.
    * destruct Hneg as [[Hz Hnone] | [Hlt [Hin Hbound]]].
      { left. split; [exact Hz|].
        intros x Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | [Hin | Hin]].
        - apply Hnone in Hin. exact Hin.
        - subst x. lia.
        - inversion Hin.
      }
      right. split; [exact Hlt|].
      split.
      { apply in_or_app. left. exact Hin. }
      intros x Hinx Hxneg.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hbound; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
    * right. split; [lia|].
      split.
      { apply in_or_app. right. left. reflexivity. }
      intros x Hinx Hxpos.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { destruct Hpos as [[Hz Hnone] | [Hmp [Hminin Hmin]]].
        - exfalso. eapply Hnone; eauto.
        - assert (Znth i input_l 0 < minpos) by lia.
          specialize (Hmin x Hin1 Hxpos).
          lia.
      }
      { subst x. lia. }
      { inversion Hin1. }
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 :
  p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix: largest_smallest_prefix i input_l maxneg minpos |- _ =>
        unfold largest_smallest_prefix in Hprefix
    end.
    match goal with
    | Hprefix: 0 <= i <= Zlength input_l /\ _ /\ _ |- _ =>
        destruct Hprefix as [Hi [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    unfold largest_negative_state, smallest_positive_state in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    repeat split; try lia.
    * destruct Hneg as [[Hz Hnone] | [Hlt [Hin Hbound]]].
      { left. split; [exact Hz|].
        intros x Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | [Hin | Hin]].
        - apply Hnone in Hin. exact Hin.
        - subst x. lia.
        - inversion Hin.
      }
      right. split; [exact Hlt|].
      split.
      { apply in_or_app. left. exact Hin. }
      intros x Hinx Hxneg.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hbound; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
    * right. split; [lia|].
      split.
      { apply in_or_app. right. left. reflexivity. }
      intros x Hinx Hxpos.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { destruct Hpos as [[Hz Hnone] | [Hmp [Hminin Hmin]]].
        - exfalso. lia.
        - assert (Znth i input_l 0 < minpos) by lia.
          specialize (Hmin x Hin1 Hxpos).
          lia.
      }
      { subst x. lia. }
      { inversion Hin1. }
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 :
  p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix: largest_smallest_prefix i input_l maxneg minpos |- _ =>
        unfold largest_smallest_prefix in Hprefix
    end.
    match goal with
    | Hprefix: 0 <= i <= Zlength input_l /\ _ /\ _ |- _ =>
        destruct Hprefix as [Hi [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    unfold largest_negative_state, smallest_positive_state in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    repeat split; try lia.
    * right. split; [lia|].
      split.
      { apply in_or_app. right. left. reflexivity. }
      intros x Hinx Hxneg.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { destruct Hneg as [[Hz Hnone] | [Hlt [Hin0 Hbound]]].
        - exfalso. eapply Hnone; eauto.
        - lia.
      }
      { subst x. lia. }
      { inversion Hin1. }
    * destruct Hpos as [[Hz Hnone] | [Hmp [Hminin Hmin]]].
      { left. split; [exact Hz|].
        intros x Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | [Hin | Hin]].
        - apply Hnone in Hin. exact Hin.
        - subst x. lia.
        - inversion Hin.
      }
      right. split; [exact Hmp|].
      split.
      { apply in_or_app. left. exact Hminin. }
      intros x Hinx Hxpos.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hmin; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 :
  p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix: largest_smallest_prefix i input_l maxneg minpos |- _ =>
        unfold largest_smallest_prefix in Hprefix
    end.
    match goal with
    | Hprefix: 0 <= i <= Zlength input_l /\ _ /\ _ |- _ =>
        destruct Hprefix as [Hi [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    unfold largest_negative_state, smallest_positive_state in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    repeat split; try lia.
    * right. split; [lia|].
      split.
      { apply in_or_app. right. left. reflexivity. }
      intros x Hinx Hxneg.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { destruct Hneg as [[Hz Hnone] | [Hlt [Hin0 Hbound]]].
        - exfalso. lia.
        - assert (Znth i input_l 0 > maxneg) by lia.
          specialize (Hbound x Hin1 Hxneg).
          lia.
      }
      { subst x. lia. }
      { inversion Hin1. }
    * destruct Hpos as [[Hz Hnone] | [Hmp [Hminin Hmin]]].
      { left. split; [exact Hz|].
        intros x Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | [Hin | Hin]].
        - apply Hnone in Hin. exact Hin.
        - subst x. lia.
        - inversion Hin.
      }
      right. split; [exact Hmp|].
      split.
      { apply in_or_app. left. exact Hminin. }
      intros x Hinx Hxpos.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hmin; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 :
  p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix: largest_smallest_prefix i input_l maxneg minpos |- _ =>
        unfold largest_smallest_prefix in Hprefix
    end.
    match goal with
    | Hprefix: 0 <= i <= Zlength input_l /\ _ /\ _ |- _ =>
        destruct Hprefix as [Hi [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    unfold largest_negative_state, smallest_positive_state in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    repeat split; try lia.
    * destruct Hneg as [[Hz Hnone] | [Hlt [Hin Hbound]]].
      { left. split; [exact Hz|].
        intros x Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | [Hin | Hin]].
        - apply Hnone in Hin. exact Hin.
        - subst x. lia.
        - inversion Hin.
      }
      right. split; [exact Hlt|].
      split.
      { apply in_or_app. left. exact Hin. }
      intros x Hinx Hxneg.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hbound; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
    * destruct Hpos as [[Hz Hnone] | [Hmp [Hminin Hmin]]].
      { left. split; [exact Hz|].
        intros x Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | [Hin | Hin]].
        - apply Hnone in Hin. exact Hin.
        - subst x. lia.
        - inversion Hin.
      }
      right. split; [exact Hmp|].
      split.
      { apply in_or_app. left. exact Hminin. }
      intros x Hinx Hxpos.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hmin; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 :
  p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix: largest_smallest_prefix i input_l maxneg minpos |- _ =>
        unfold largest_smallest_prefix in Hprefix
    end.
    match goal with
    | Hprefix: 0 <= i <= Zlength input_l /\ _ /\ _ |- _ =>
        destruct Hprefix as [Hi [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    unfold largest_negative_state, smallest_positive_state in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    repeat split; try lia.
    * destruct Hneg as [[Hz Hnone] | [Hlt [Hin Hbound]]].
      { exfalso. lia. }
      right. split; [exact Hlt|].
      split.
      { apply in_or_app. left. exact Hin. }
      intros x Hinx Hxneg.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hbound; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
    * destruct Hpos as [[Hz Hnone] | [Hmp [Hminin Hmin]]].
      { left. split; [exact Hz|].
        intros x Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | [Hin | Hin]].
        - apply Hnone in Hin. exact Hin.
        - subst x. lia.
        - inversion Hin.
      }
      right. split; [exact Hmp|].
      split.
      { apply in_or_app. left. exact Hminin. }
      intros x Hinx Hxpos.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hmin; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 :
  p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix: largest_smallest_prefix i input_l maxneg minpos |- _ =>
        unfold largest_smallest_prefix in Hprefix
    end.
    match goal with
    | Hprefix: 0 <= i <= Zlength input_l /\ _ /\ _ |- _ =>
        destruct Hprefix as [Hi [Hneg Hpos]]
    end.
    unfold largest_smallest_prefix.
    unfold largest_negative_state, smallest_positive_state in *.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    repeat split; try lia.
    * destruct Hneg as [[Hz Hnone] | [Hlt [Hin Hbound]]].
      { left. split; [exact Hz|].
        intros x Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | [Hin | Hin]].
        - apply Hnone in Hin. exact Hin.
        - subst x. lia.
        - inversion Hin.
      }
      right. split; [exact Hlt|].
      split.
      { apply in_or_app. left. exact Hin. }
      intros x Hinx Hxneg.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hbound; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
    * destruct Hpos as [[Hz Hnone] | [Hmp [Hminin Hmin]]].
      { exfalso. lia. }
      right. split; [exact Hmp|].
      split.
      { apply in_or_app. left. exact Hminin. }
      intros x Hinx Hxpos.
      apply in_app_or in Hinx.
      destruct Hinx as [Hin1 | [Hin1 | Hin1]].
      { eapply Hmin; eauto. }
      { subst x. lia. }
      { inversion Hin1. }
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 :
  p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists (maxneg :: minpos :: nil).
  Exists 2.
  Exists retval_2.
  split_pure_spatial.
  - cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2).
    cancel (IntArray.full lst_pre lst_size_pre input_l).
    unfold IntArray.full, store_array.
    simpl.
    cancel.
    entailer!.
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold problem_136_spec.
    exists maxneg, minpos.
    split; [reflexivity|].
    split.
    * assert (i = lst_size_pre) by lia.
      subst i.
      rewrite <- H4.
      exact H8.
    * unfold largest_smallest_prefix in H8.
      destruct H8 as [_ [Hneg Hpos]].
      assert (Hi : i = Zlength input_l) by lia.
      assert (Hsub : sublist 0 i input_l = input_l).
      { apply sublist_self. exact Hi. }
      rewrite Hsub in Hneg, Hpos.
      split.
      { unfold is_largest_negative, neg_option_of_value.
        unfold largest_negative_state in Hneg.
        destruct Hneg as [[Hzero Hnone] | [Hlt [Hin Hbound]]].
        - subst maxneg. rewrite Z.eqb_refl. exact Hnone.
        - destruct (Z.eqb maxneg 0) eqn:Heq.
          + apply Z.eqb_eq in Heq. lia.
          + repeat split; auto.
      }
      { unfold is_smallest_positive, pos_option_of_value.
        unfold smallest_positive_state in Hpos.
        destruct Hpos as [[Hzero Hnone] | [Hgt [Hin Hbound]]].
        - subst minpos. rewrite Z.eqb_refl. exact Hnone.
        - destruct (Z.eqb minpos 0) eqn:Heq.
          + apply Z.eqb_eq in Heq. lia.
          + repeat split; auto.
      }
Qed.
