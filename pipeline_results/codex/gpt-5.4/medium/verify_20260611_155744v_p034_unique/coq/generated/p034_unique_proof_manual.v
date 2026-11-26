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
From SimpleC.EE.CAV.verify_20260611_155744v_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists l0.
  split_pure_spatial.
  - cancel (IntArray.full a_pre n_pre l0).
  - split_pures.
    + dump_pre_spatial. rewrite app_nil_l. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold contains_spec. right. split; [reflexivity | simpl; tauto].
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hl2len : 0 < Zlength l2_2).
  { rewrite H1 in Hlen. rewrite Zlength_app in Hlen. rewrite <- H2 in Hlen. lia. }
  destruct l2_2 as [|a rest].
  { rewrite Zlength_nil in Hl2len. lia. }
  assert (Ha : a = Znth i l0 0).
  { rewrite H1.
    rewrite app_Znth2 by (rewrite H2; lia).
    replace (i - Zlength l1_2) with 0 by lia.
    simpl.
    reflexivity. }
  Exists (l1_2 ++ a :: nil).
  Exists rest.
  split_pure_spatial.
  - cancel (IntArray.full a_pre n_pre l0).
  - split_pures.
    + dump_pre_spatial. rewrite H1. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H2. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold contains_spec in *.
      destruct H5 as [[Hret Hin] | [Hret Hnotin]].
      * discriminate.
      * right. split; [reflexivity |].
        intro Hinall.
        apply in_app_or in Hinall.
        destruct Hinall as [Hin | Hin].
        { apply Hnotin. exact Hin. }
        simpl in Hin.
        destruct Hin as [Heq | []].
        apply H.
        rewrite <- Ha.
        exact Heq.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a_pre n_pre l0).
  - dump_pre_spatial.
    assert (Hi : i = n_pre) by lia.
    assert (Hl1len : Zlength l1 = n_pre) by lia.
    assert (Hl2len : Zlength l2 = 0).
    { rewrite H0 in Hlen. rewrite Zlength_app in Hlen. rewrite Hl1len in Hlen. lia. }
    apply Zlength_nil_inv in Hl2len.
    subst l2.
    rewrite app_nil_r in H0.
    subst l0.
    exact H4.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a_pre n_pre l0).
  - dump_pre_spatial.
    assert (Hl2len : 0 < Zlength l2).
    { rewrite H1 in Hlen. rewrite Zlength_app in Hlen. rewrite <- H2 in Hlen. lia. }
    destruct l2 as [|a rest].
    { rewrite Zlength_nil in Hl2len. lia. }
    assert (Ha : a = Znth i l0 0).
    { rewrite H1.
      rewrite app_Znth2 by (rewrite H2; lia).
      replace (i - Zlength l1) with 0 by lia.
      simpl.
      reflexivity. }
    rewrite H1. simpl.
    unfold contains_spec in *.
    left.
    split; [reflexivity |].
    apply in_or_app. right. simpl. left.
    rewrite Ha.
    exact H.
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil Z).
  Exists lv.
  Exists 0.
  Exists retval_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  change (IntArray.full retval_2 0 nil) with (IntArray.seg retval_2 0 0 nil).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre lv).
    cancel (IntArray.undef_seg retval_2 0 l_size_pre).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite app_nil_l. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros x0 Hc.
      unfold contains_spec in Hc.
      destruct Hc as [[Hret Hin] | [Hret Hnin]].
      * inversion Hin.
      * right. split; assumption.
    + dump_pre_spatial.
      intros x0 Hc.
      unfold contains_spec in Hc.
      destruct Hc as [[Hret Hin] | [Hret Hnin]].
      * inversion Hin.
      * right. split; assumption.
    + dump_pre_spatial. constructor.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct l2_2 as [|a rest].
  { rewrite H6 in Hlen. rewrite Zlength_app in Hlen. cbn in Hlen.
    rewrite H7 in Hlen.
    lia. }
  assert (Ha : a = Znth i lv 0).
  { rewrite H6.
    rewrite app_Znth2 by (rewrite H7; lia).
    replace (i - Zlength l1_2) with 0 by lia.
    simpl.
    reflexivity. }
  Exists (out_l_2 ++ Znth i lv 0 :: nil).
  Exists (l1_2 ++ a :: nil).
  Exists rest.
  Exists 0.
  Exists data.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> out_data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> out_size_2).
    cancel (IntArray.full l_pre l_size_pre lv).
    cancel (IntArray.full data (output_size + 1) (out_l_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite H6. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H7. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H10. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros x0 Hc.
      unfold contains_spec in Hc.
      unfold contains_spec in H.
      destruct Hc as [[Hret Hin] | [Hret Hnin]].
      * simpl in Hin. destruct Hin as [Hx | Hin].
        { subst x0. rewrite Hret in H. discriminate. }
        apply H12. left. split; [reflexivity | exact Hin].
      * discriminate.
    + dump_pre_spatial.
      intros x0 Hc.
      unfold contains_spec in Hc.
      unfold contains_spec.
      destruct Hc as [[Hret Hin] | [Hret Hnin]].
      * destruct H13 with (x0 := x0); [left; split; assumption |].
        intro Hcontra. simpl in Hcontra. destruct Hcontra as [Hx | Hin'].
        { subst x0. rewrite H8 in H. discriminate. }
        contradiction.
      * discriminate.
    + dump_pre_spatial.
      apply NoDup_app.
      * exact H14.
      * constructor; [| constructor].
      * intros x Hxin Hxsingle.
        simpl in Hxsingle. destruct Hxsingle as [Hx | []]. subst x.
        unfold contains_spec in H8.
        destruct H8 as [[Hret Hin] | [Hret Hnin]].
        { discriminate. }
        apply Hnin. exact Hxin.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct l2_2 as [|a rest].
  { rewrite H6 in Hlen. rewrite Zlength_app in Hlen. cbn in Hlen.
    rewrite H7 in Hlen.
    lia. }
  Exists out_l_2.
  Exists (l1_2 ++ a :: nil).
  Exists rest.
  Exists 0.
  Exists data.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> out_data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> out_size_2).
    cancel (IntArray.full l_pre l_size_pre lv).
    cancel (IntArray.full data output_size out_l_2).
    cancel (IntArray.undef_seg data output_size l_size_pre).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite H6. simpl. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H7. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros x0 Hc. apply H12 in Hc.
      rewrite H6 in Hc. rewrite Hl2 in Hc.
      unfold contains_spec in *.
      destruct Hc as [[Hret Hin] | [Hret Hnin]].
      * left. split; [assumption | simpl; right; assumption].
      * discriminate.
    + dump_pre_spatial.
      intros x0 Hc.
      unfold contains_spec in Hc.
      destruct Hc as [[Hret Hin] | [Hret Hnin]].
      * simpl in Hin. destruct Hin as [Hx | Hin].
        { subst x0. exact H. }
        apply H13. left. split; [assumption | exact Hin].
      * discriminate.
    + dump_pre_spatial. exact H14.
Qed.
