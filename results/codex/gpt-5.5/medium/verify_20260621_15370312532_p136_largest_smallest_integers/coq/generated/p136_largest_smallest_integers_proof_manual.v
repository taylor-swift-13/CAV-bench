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
From SimpleC.SL Require Import Mem SeparationLogic ArrayLib.
From SimpleC.EE.CAV.verify_20260621_15370312532_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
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
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
  rewrite Zsublist_nil by lia.
  entailer!.
Qed. 

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
  destruct H9 as [Hpre [Hneg Hpos]].
  split; [lia|].
  assert (Hrange : 0 <= i < Zlength input_l) by lia.
  rewrite (@sublist_split Z 0 (i + 1) i input_l) by lia.
  rewrite (@sublist_single Z 0 i input_l) by lia.
  split.
  - destruct Hneg as [[Hz Hnone] | [Hn [Hin Hmax]]].
    + left. split; [lia|].
      intros x Hinx Hxneg.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [specialize (Hnone x Hinx); lia|subst; lia].
    + right. split; [lia|].
      split; [apply in_or_app; left; exact Hin|].
      intros x Hinx Hxneg.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hmax; auto|subst; lia].
  - subst minpos.
    right.
    split; [lia|].
    split; [apply in_or_app; right; simpl; auto|].
    intros x Hinx Hxpos.
    apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [|subst; lia].
    destruct Hpos as [[Hz Hnone] | [Hp [Hin Hpmin]]]; [specialize (Hnone x Hinx); lia|lia].
Qed. 

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
  destruct H10 as [Hpre [Hneg Hpos]].
  split; [lia|].
  assert (Hrange : 0 <= i < Zlength input_l) by lia.
  rewrite (@sublist_split Z 0 (i + 1) i input_l) by lia.
  rewrite (@sublist_single Z 0 i input_l) by lia.
  split.
  - destruct Hneg as [[Hz Hnone] | [Hn [Hin Hmax]]].
    + left. split; [lia|].
      intros x Hinx Hxneg.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [specialize (Hnone x Hinx); lia|subst; lia].
    + right. split; [lia|].
      split; [apply in_or_app; left; exact Hin|].
      intros x Hinx Hxneg.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hmax; auto|subst; lia].
  - right.
    split; [lia|].
    split; [apply in_or_app; right; simpl; auto|].
    intros x Hinx Hxpos.
    apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [|subst; lia].
    destruct Hpos as [[Hz Hnone] | [Hp [Hin Hpmin]]]; [subst; lia|].
    specialize (Hpmin x Hinx Hxpos); lia.
Qed. 

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
  destruct H9 as [Hpre [Hneg Hpos]].
  split; [lia|].
  assert (Hrange : 0 <= i < Zlength input_l) by lia.
  rewrite (@sublist_split Z 0 (i + 1) i input_l) by lia.
  rewrite (@sublist_single Z 0 i input_l) by lia.
  split.
  - subst maxneg.
    right.
    split; [lia|].
    split; [apply in_or_app; right; simpl; auto|].
    intros x Hinx Hxneg.
    apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [|subst; lia].
    destruct Hneg as [[Hz Hnone] | [Hn [Hin Hmax]]]; [specialize (Hnone x Hinx); lia|lia].
  - destruct Hpos as [[Hz Hnone] | [Hp [Hin Hpmin]]].
    + left. split; [lia|].
      intros x Hinx Hxpos.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [specialize (Hnone x Hinx); lia|subst; lia].
    + right. split; [lia|].
      split; [apply in_or_app; left; exact Hin|].
      intros x Hinx Hxpos.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hpmin; auto|subst; lia].
Qed. 

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
  destruct H10 as [Hpre [Hneg Hpos]].
  split; [lia|].
  assert (Hrange : 0 <= i < Zlength input_l) by lia.
  rewrite (@sublist_split Z 0 (i + 1) i input_l) by lia.
  rewrite (@sublist_single Z 0 i input_l) by lia.
  split.
  - right.
    split; [lia|].
    split; [apply in_or_app; right; simpl; auto|].
    intros x Hinx Hxneg.
    apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [|subst; lia].
    destruct Hneg as [[Hz Hnone] | [Hn [Hin Hmax]]]; [subst; lia|].
    specialize (Hmax x Hinx Hxneg); lia.
  - destruct Hpos as [[Hz Hnone] | [Hp [Hin Hpmin]]].
    + left. split; [lia|].
      intros x Hinx Hxpos.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [specialize (Hnone x Hinx); lia|subst; lia].
    + right. split; [lia|].
      split; [apply in_or_app; left; exact Hin|].
      intros x Hinx Hxpos.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hpmin; auto|subst; lia].
Qed. 

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
  destruct H8 as [Hpre [Hneg Hpos]].
  split; [lia|].
  assert (Hrange : 0 <= i < Zlength input_l) by lia.
  rewrite (@sublist_split Z 0 (i + 1) i input_l) by lia.
  rewrite (@sublist_single Z 0 i input_l) by lia.
  split.
  - destruct Hneg as [[Hz Hnone] | [Hn [Hin Hmax]]].
    + left. split; [lia|].
      intros x Hinx Hxneg.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [specialize (Hnone x Hinx); lia|subst; lia].
    + right. split; [lia|].
      split; [apply in_or_app; left; exact Hin|].
      intros x Hinx Hxneg.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hmax; auto|subst; lia].
  - destruct Hpos as [[Hz Hnone] | [Hp [Hin Hpmin]]].
    + left. split; [lia|].
      intros x Hinx Hxpos.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [specialize (Hnone x Hinx); lia|subst; lia].
    + right. split; [lia|].
      split; [apply in_or_app; left; exact Hin|].
      intros x Hinx Hxpos.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hpmin; auto|subst; lia].
Qed. 

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
  destruct H10 as [Hpre [Hneg Hpos]].
  split; [lia|].
  assert (Hrange : 0 <= i < Zlength input_l) by lia.
  rewrite (@sublist_split Z 0 (i + 1) i input_l) by lia.
  rewrite (@sublist_single Z 0 i input_l) by lia.
  split.
  - destruct Hneg as [[Hz Hnone] | [Hn [Hin Hmax]]]; [subst; lia|].
    right. split; [lia|].
    split; [apply in_or_app; left; exact Hin|].
    intros x Hinx Hxneg.
    apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hmax; auto|subst; lia].
  - destruct Hpos as [[Hz Hnone] | [Hp [Hin Hpmin]]].
    + left. split; [lia|].
      intros x Hinx Hxpos.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [specialize (Hnone x Hinx); lia|subst; lia].
    + right. split; [lia|].
      split; [apply in_or_app; left; exact Hin|].
      intros x Hinx Hxpos.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hpmin; auto|subst; lia].
Qed. 

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state in *.
  destruct H10 as [Hpre [Hneg Hpos]].
  split; [lia|].
  assert (Hrange : 0 <= i < Zlength input_l) by lia.
  rewrite (@sublist_split Z 0 (i + 1) i input_l) by lia.
  rewrite (@sublist_single Z 0 i input_l) by lia.
  split.
  - destruct Hneg as [[Hz Hnone] | [Hn [Hin Hmax]]].
    + left. split; [lia|].
      intros x Hinx Hxneg.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [specialize (Hnone x Hinx); lia|subst; lia].
    + right. split; [lia|].
      split; [apply in_or_app; left; exact Hin|].
      intros x Hinx Hxneg.
      apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hmax; auto|subst; lia].
  - destruct Hpos as [[Hz Hnone] | [Hp [Hin Hpmin]]]; [subst; lia|].
    right. split; [lia|].
    split; [apply in_or_app; left; exact Hin|].
    intros x Hinx Hxpos.
    apply in_app_or in Hinx as [Hinx | [Hinx | []]]; [apply Hpmin; auto|subst; lia].
Qed. 

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists (maxneg :: minpos :: nil) 2 retval_2.
  entailer!.
  - rewrite (IntArray.full_unfold retval_2 2 (minpos :: nil) maxneg).
    rewrite (IntArray.seg_unfold retval_2 1 2 nil minpos).
    rewrite (IntArray.seg_empty retval_2 2 2).
    entailer!.
  - unfold problem_136_spec.
    exists maxneg, minpos.
    split; [reflexivity|].
    split.
    + replace i with (Zlength input_l) in H8 by lia.
      exact H8.
    + assert (Hprefix : largest_smallest_prefix (Zlength input_l) input_l maxneg minpos).
      { replace (Zlength input_l) with i by lia. exact H8. }
      unfold largest_smallest_prefix in Hprefix.
      destruct Hprefix as [Hrange [Hneg Hpos]].
      assert (Hfull : sublist 0 (Zlength input_l) input_l = input_l).
      { unfold sublist.
        rewrite Zlength_correct, Nat2Z.id.
        rewrite firstn_all2 by lia.
        reflexivity. }
      rewrite Hfull in Hneg, Hpos.
      destruct Hneg as [[Hmax0 Hnone] | [Hmaxlt [Hmaxin Hmax]]];
      destruct Hpos as [[Hmin0 Hnonep] | [Hmingt [Hminin Hmin]]].
      * unfold neg_option_of_value, pos_option_of_value,
          is_largest_negative, is_smallest_positive.
        rewrite Hmax0, Hmin0, !Z.eqb_refl. split; auto.
      * unfold neg_option_of_value, pos_option_of_value,
          is_largest_negative, is_smallest_positive.
        rewrite Hmax0, Z.eqb_refl.
        destruct (minpos =? 0) eqn:Hminz; [apply Z.eqb_eq in Hminz; lia|].
        split; auto.
      * unfold neg_option_of_value, pos_option_of_value,
          is_largest_negative, is_smallest_positive.
        destruct (maxneg =? 0) eqn:Hmaxz; [apply Z.eqb_eq in Hmaxz; lia|].
        rewrite Hmin0, Z.eqb_refl.
        split; auto.
      * unfold neg_option_of_value, pos_option_of_value,
          is_largest_negative, is_smallest_positive.
        destruct (maxneg =? 0) eqn:Hmaxz; [apply Z.eqb_eq in Hmaxz; lia|].
        destruct (minpos =? 0) eqn:Hminz; [apply Z.eqb_eq in Hminz; lia|].
        split; auto.
Qed. 
