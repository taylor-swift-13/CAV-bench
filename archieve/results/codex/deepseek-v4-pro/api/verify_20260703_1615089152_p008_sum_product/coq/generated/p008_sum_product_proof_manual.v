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
From SimpleC.EE.CAV.verify_20260703_1615089152_p008_sum_product Require Import p008_sum_product_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p008_sum_product.
Local Open Scope sac.

Lemma prefix_sum_0 : forall l, prefix_sum l 0 = 0.
Proof.
  intros l. unfold prefix_sum, sublist. simpl. reflexivity.
Qed.

Lemma prefix_product_0 : forall l, prefix_product l 0 = 1.
Proof.
  intros l. unfold prefix_product, sublist. simpl. reflexivity.
Qed.

Lemma prefix_sum_step : forall l i,
  0 <= i < Zlength l ->
  prefix_sum l (i + 1) = prefix_sum l i + Znth i l 0.
Proof.
  intros l i Hi.
  unfold prefix_sum.
  assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ sublist i (i + 1) l).
  { apply sublist_split; lia. }
  rewrite Hsplit.
  assert (Hsingle : sublist i (i + 1) l = Znth i l 0 :: nil).
  { apply sublist_single; lia. }
  rewrite Hsingle.
  rewrite fold_left_app.
  simpl. lia.
Qed.

Lemma prefix_product_step : forall l i,
  0 <= i < Zlength l ->
  prefix_product l (i + 1) = prefix_product l i * Znth i l 0.
Proof.
  intros l i Hi.
  unfold prefix_product.
  assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ sublist i (i + 1) l).
  { apply sublist_split; lia. }
  rewrite Hsplit.
  assert (Hsingle : sublist i (i + 1) l = Znth i l 0 :: nil).
  { apply sublist_single; lia. }
  rewrite Hsingle.
  rewrite fold_left_app.
  simpl. lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Proof.
  pre_process.
  sep_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros Hlen.
  entailer!.
  - unfold prefix_sum_product_int_range in *.
    match goal with
    | H: forall i0, 0 <= i0 <= numbers_size_pre -> _ |- _ =>
      destruct (H (i + 1)) as [Hsum_range _]
    end.
    + lia.
    + match goal with
      | H: sum = prefix_sum lv i |- _ => rewrite H in *
      end.
      assert (Hi_len : 0 <= i < Zlength lv) by lia.
      rewrite (prefix_sum_step lv i Hi_len) in Hsum_range.
      lia.
  - unfold prefix_sum_product_int_range in *.
    match goal with
    | H: forall i0, 0 <= i0 <= numbers_size_pre -> _ |- _ =>
      destruct (H (i + 1)) as [Hsum_range _]
    end.
    + lia.
    + match goal with
      | H: sum = prefix_sum lv i |- _ => rewrite H in *
      end.
      assert (Hi_len : 0 <= i < Zlength lv) by lia.
      rewrite (prefix_sum_step lv i Hi_len) in Hsum_range.
      lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  sep_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros Hlen.
  entailer!.
  - unfold prefix_sum_product_int_range in *.
    match goal with
    | H: forall i0, 0 <= i0 <= numbers_size_pre -> _ |- _ =>
      destruct (H (i + 1)) as [_ Hprod_range]
    end.
    + lia.
    + match goal with
      | H: product = prefix_product lv i |- _ => rewrite H in *
      end.
      assert (Hi_len : 0 <= i < Zlength lv) by lia.
      rewrite (prefix_product_step lv i Hi_len) in Hprod_range.
      lia.
  - unfold prefix_sum_product_int_range in *.
    match goal with
    | H: forall i0, 0 <= i0 <= numbers_size_pre -> _ |- _ =>
      destruct (H (i + 1)) as [_ Hprod_range]
    end.
    + lia.
    + match goal with
      | H: product = prefix_product lv i |- _ => rewrite H in *
      end.
      assert (Hi_len : 0 <= i < Zlength lv) by lia.
      rewrite (prefix_product_step lv i Hi_len) in Hprod_range.
      lia.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  exists lv.
  unfold andp, coq_prop.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - lia.
  - lia.
  - apply prefix_sum_0.
  - apply prefix_product_0.
  - apply H5.
  - apply H6.
  - assumption.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  sep_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros Hlen.
  entailer!.
  - lia.
  - lia.
  - match goal with
    | H: sum = prefix_sum lv i |- _ => rewrite H
    end.
    assert (Hi_len : 0 <= i < Zlength lv) by lia.
    rewrite prefix_sum_step; auto.
  - match goal with
    | H: product = prefix_product lv i |- _ => rewrite H
    end.
    assert (Hi_len : 0 <= i < Zlength lv) by lia.
    rewrite prefix_product_step; auto.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  sep_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros Hlen.
  entailer!.
  {
    unfold problem_8_spec.
    match goal with
    | H: sum = prefix_sum lv i |- _ => rewrite H
    end.
    match goal with
    | H: product = prefix_product lv i |- _ => rewrite H
    end.
    match goal with
    | H: i >= numbers_size_pre, H0: i <= numbers_size_pre |- _ =>
      assert (Hi_eq : i = numbers_size_pre) by lia;
      rewrite Hi_eq
    end.
    unfold prefix_sum, prefix_product.
    rewrite Hlen.
    rewrite (sublist_self lv (Zlength lv)) by reflexivity.
    split; reflexivity.
  }
Qed.
