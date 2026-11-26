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
From SimpleC.EE.CAV.verify_20260626_04433524648_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p136_largest_smallest_integers.
Local Open Scope sac.

Lemma sublist_step_cons : forall (l : list Z) (i : Z),
  0 <= i -> i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil)%list.
Proof.
  intros l i Hi HiLen.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  reflexivity.
Qed.

Lemma In_sublist_step : forall (l : list Z) (i : Z),
  0 <= i -> i < Zlength l ->
  In (Znth i l 0) (sublist 0 (i + 1) l).
Proof.
  intros l i Hi HiLen.
  rewrite sublist_step_cons by lia.
  apply in_app_iff. right. simpl. left. reflexivity.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 : p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold largest_smallest_prefix.
  repeat split; try lia.
  + unfold largest_negative_state. left. split; try reflexivity.
    intros x Hx. rewrite Zsublist_nil in Hx by lia. inversion Hx.
  + unfold smallest_positive_state. left. split; try reflexivity.
    intros x Hx. rewrite Zsublist_nil in Hx by lia. inversion Hx.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  match goal with H : largest_smallest_prefix i input_l maxneg minpos |- _ => pose proof H as Hpre end.
  unfold largest_smallest_prefix in Hpre.
  destruct Hpre as [Hrange [Hln Hsp]].
  unfold largest_smallest_prefix.
  repeat split; try lia.
  + unfold largest_negative_state in *.
    destruct Hln as [[Hmn0 Hno_neg] | [Hmn_neg [Hmn_in Hmn_max]]].
    * left. split; try exact Hmn0.
      intros x Hx.
      rewrite (sublist_step_cons input_l i) in Hx by lia.
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      -- apply Hno_neg. exact Hx.
      -- simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * right. split; try exact Hmn_neg. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmn_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmn_max. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
  + unfold smallest_positive_state in *.
    destruct Hsp as [[Hmp0 Hno_pos] | [Hmp_pos [Hmp_in Hmp_min]]].
    * right. split; try lia. split.
      -- apply In_sublist_step; lia.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         intros Hxpos. apply Hno_pos in Hx. exfalso. apply Hx. exact Hxpos.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  match goal with H : largest_smallest_prefix i input_l maxneg minpos |- _ => pose proof H as Hpre end.
  unfold largest_smallest_prefix in Hpre.
  destruct Hpre as [Hrange [Hln Hsp]].
  unfold largest_smallest_prefix.
  repeat split; try lia.
  + unfold largest_negative_state in *.
    destruct Hln as [[Hmn0 Hno_neg] | [Hmn_neg [Hmn_in Hmn_max]]].
    * left. split; try exact Hmn0.
      intros x Hx.
      rewrite (sublist_step_cons input_l i) in Hx by lia.
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      -- apply Hno_neg. exact Hx.
      -- simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * right. split; try exact Hmn_neg. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmn_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmn_max. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
  + unfold smallest_positive_state in *.
    destruct Hsp as [[Hmp0 Hno_pos] | [Hmp_pos [Hmp_in Hmp_min]]].
    * lia.
    * right. split; try lia. split.
      -- apply In_sublist_step; lia.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         intros Hxpos. pose proof (Hmp_min x Hx Hxpos) as Hle. lia.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  match goal with H : largest_smallest_prefix i input_l maxneg minpos |- _ => pose proof H as Hpre end.
  unfold largest_smallest_prefix in Hpre.
  destruct Hpre as [Hrange [Hln Hsp]].
  unfold largest_smallest_prefix.
  repeat split; try lia.
  + unfold largest_negative_state in *.
    destruct Hln as [[Hmn0 Hno_neg] | [Hmn_neg [Hmn_in Hmn_max]]].
    * right. split; try lia. split.
      -- apply In_sublist_step; lia.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         intros Hxneg. apply Hno_neg in Hx. exfalso. apply Hx. exact Hxneg.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * lia.
  + unfold smallest_positive_state in *.
    destruct Hsp as [[Hmp0 Hno_pos] | [Hmp_pos [Hmp_in Hmp_min]]].
    * left. split; try exact Hmp0.
      intros x Hx.
      rewrite (sublist_step_cons input_l i) in Hx by lia.
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      -- apply Hno_pos. exact Hx.
      -- simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * right. split; try exact Hmp_pos. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmp_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmp_min. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  match goal with H : largest_smallest_prefix i input_l maxneg minpos |- _ => pose proof H as Hpre end.
  unfold largest_smallest_prefix in Hpre.
  destruct Hpre as [Hrange [Hln Hsp]].
  unfold largest_smallest_prefix.
  repeat split; try lia.
  + unfold largest_negative_state in *.
    destruct Hln as [[Hmn0 Hno_neg] | [Hmn_neg [Hmn_in Hmn_max]]].
    * lia.
    * right. split; try lia. split.
      -- apply In_sublist_step; lia.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         intros Hxneg. pose proof (Hmn_max x Hx Hxneg) as Hle. lia.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
  + unfold smallest_positive_state in *.
    destruct Hsp as [[Hmp0 Hno_pos] | [Hmp_pos [Hmp_in Hmp_min]]].
    * left. split; try exact Hmp0.
      intros x Hx.
      rewrite (sublist_step_cons input_l i) in Hx by lia.
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      -- apply Hno_pos. exact Hx.
      -- simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * right. split; try exact Hmp_pos. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmp_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmp_min. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  match goal with H : largest_smallest_prefix i input_l maxneg minpos |- _ => pose proof H as Hpre end.
  unfold largest_smallest_prefix in Hpre.
  destruct Hpre as [Hrange [Hln Hsp]].
  unfold largest_smallest_prefix.
  repeat split; try lia.
  + unfold largest_negative_state in *.
    destruct Hln as [[Hmn0 Hno_neg] | [Hmn_neg [Hmn_in Hmn_max]]].
    * left. split; try exact Hmn0.
      intros x Hx.
      rewrite (sublist_step_cons input_l i) in Hx by lia.
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      -- apply Hno_neg. exact Hx.
      -- simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * right. split; try exact Hmn_neg. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmn_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmn_max. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
  + unfold smallest_positive_state in *.
    destruct Hsp as [[Hmp0 Hno_pos] | [Hmp_pos [Hmp_in Hmp_min]]].
    * left. split; try exact Hmp0.
      intros x Hx.
      rewrite (sublist_step_cons input_l i) in Hx by lia.
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      -- apply Hno_pos. exact Hx.
      -- simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * right. split; try exact Hmp_pos. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmp_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmp_min. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  match goal with H : largest_smallest_prefix i input_l maxneg minpos |- _ => pose proof H as Hpre end.
  unfold largest_smallest_prefix in Hpre.
  destruct Hpre as [Hrange [Hln Hsp]].
  unfold largest_smallest_prefix.
  repeat split; try lia.
  + unfold largest_negative_state in *.
    destruct Hln as [[Hmn0 Hno_neg] | [Hmn_neg [Hmn_in Hmn_max]]].
    * lia.
    * right. split; try exact Hmn_neg. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmn_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmn_max. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
  + unfold smallest_positive_state in *.
    destruct Hsp as [[Hmp0 Hno_pos] | [Hmp_pos [Hmp_in Hmp_min]]].
    * left. split; try exact Hmp0.
      intros x Hx.
      rewrite (sublist_step_cons input_l i) in Hx by lia.
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      -- apply Hno_pos. exact Hx.
      -- simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * right. split; try exact Hmp_pos. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmp_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmp_min. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  match goal with H : largest_smallest_prefix i input_l maxneg minpos |- _ => pose proof H as Hpre end.
  unfold largest_smallest_prefix in Hpre.
  destruct Hpre as [Hrange [Hln Hsp]].
  unfold largest_smallest_prefix.
  repeat split; try lia.
  + unfold largest_negative_state in *.
    destruct Hln as [[Hmn0 Hno_neg] | [Hmn_neg [Hmn_in Hmn_max]]].
    * left. split; try exact Hmn0.
      intros x Hx.
      rewrite (sublist_step_cons input_l i) in Hx by lia.
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      -- apply Hno_neg. exact Hx.
      -- simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
    * right. split; try exact Hmn_neg. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmn_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmn_max. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
  + unfold smallest_positive_state in *.
    destruct Hsp as [[Hmp0 Hno_pos] | [Hmp_pos [Hmp_in Hmp_min]]].
    * lia.
    * right. split; try exact Hmp_pos. split.
      -- rewrite (sublist_step_cons input_l i) by lia.
         apply in_app_iff. left. exact Hmp_in.
      -- intros x Hx.
         rewrite (sublist_step_cons input_l i) in Hx by lia.
         apply in_app_or in Hx. destruct Hx as [Hx | Hx].
         ++ apply Hmp_min. exact Hx.
         ++ simpl in Hx. destruct Hx as [Hx | []]. subst x. lia.
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists (maxneg :: minpos :: nil)%list 2 retval_2.
  entailer!.
  all: try lia.
  try (simpl; lia).
  try (rewrite IntArray.full_unfold; rewrite IntArray.seg_unfold; rewrite IntArray.seg_empty; entailer!).
  all: try lia.
  unfold problem_136_spec.
  exists maxneg, minpos.
  split; [reflexivity |].
  split.
  + assert (Hi : i = Zlength input_l) by lia.
    rewrite Hi in H7. exact H7.
  + assert (Hi : i = Zlength input_l) by lia.
    assert (Hsub : sublist 0 (Zlength input_l) input_l = input_l).
    { apply sublist_self. reflexivity. }
    assert (Hln : largest_negative_state input_l maxneg).
    { pose proof H7 as H7c. cbn in H7c.
      destruct H7c as [_ [Hln _]].
      rewrite Hi in Hln. rewrite Hsub in Hln. exact Hln. }
    assert (Hsp : smallest_positive_state input_l minpos).
    { pose proof H7 as H7c. cbn in H7c.
      destruct H7c as [_ [_ Hsp]].
      rewrite Hi in Hsp. rewrite Hsub in Hsp. exact Hsp. }
    assert (Hlarge : is_largest_negative input_l (neg_option_of_value maxneg)).
    { unfold is_largest_negative, neg_option_of_value.
      destruct (maxneg =? 0) eqn:Heq; cbn.
      - destruct Hln as [[Hmn0 Hno_neg] | [Hmn_neg _]].
        + intros x Hx. apply Hno_neg. exact Hx.
        + apply Z.eqb_eq in Heq. lia.
      - apply Z.eqb_neq in Heq.
        split.
        + destruct Hln as [[Hmn0 _] | [Hmn_neg _]]; [lia | exact Hmn_neg].
        + split.
          * destruct Hln as [[Hmn0 _] | [_ [Hmn_in _]]]; [lia | exact Hmn_in].
          * intros x Hx Hxneg.
            destruct Hln as [[Hmn0 _] | [_ [_ Hmn_max]]]; [lia | apply Hmn_max; assumption]. }
    assert (Hsmall : is_smallest_positive input_l (pos_option_of_value minpos)).
    { unfold is_smallest_positive, pos_option_of_value.
      destruct (minpos =? 0) eqn:Heq; cbn.
      - destruct Hsp as [[Hmp0 Hno_pos] | [Hmp_pos _]].
        + intros x Hx. apply Hno_pos. exact Hx.
        + apply Z.eqb_eq in Heq. lia.
      - apply Z.eqb_neq in Heq.
        split.
        + destruct Hsp as [[Hmp0 _] | [Hmp_pos _]]; [lia | exact Hmp_pos].
        + split.
          * destruct Hsp as [[Hmp0 _] | [_ [Hmp_in _]]]; [lia | exact Hmp_in].
          * intros x Hx Hxpos.
            destruct Hsp as [[Hmp0 _] | [_ [_ Hmp_min]]]; [lia | apply Hmp_min; assumption]. }
    exact (conj Hlarge Hsmall).
Qed.
