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
From SimpleC.EE.CAV.verify_20260618_11225727303_p008_sum_product Require Import p008_sum_product_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p008_sum_product.
Local Open Scope sac.

Lemma proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures; dump_pre_spatial.
  - match goal with
    | Hrange : prefix_sum_product_int_range lv numbers_size0 |- _ =>
        specialize (Hrange (i + 1));
        destruct Hrange as [Hsum_range _]; [lia |]
    end.
    unfold prefix_sum in Hsum_range.
    rewrite (sublist_split 0 (i + 1) i lv) in Hsum_range by lia.
    rewrite (sublist_single 0 i lv) in Hsum_range by lia.
    rewrite fold_left_app in Hsum_range.
    simpl in Hsum_range.
    change (fold_left Z.add (sublist 0 i lv) 0) with (prefix_sum lv i) in Hsum_range.
    rewrite <- H2 in Hsum_range.
    exact (proj2 Hsum_range).
  - match goal with
    | Hrange : prefix_sum_product_int_range lv numbers_size0 |- _ =>
        specialize (Hrange (i + 1));
        destruct Hrange as [Hsum_range _]; [lia |]
    end.
    unfold prefix_sum in Hsum_range.
    rewrite (sublist_split 0 (i + 1) i lv) in Hsum_range by lia.
    rewrite (sublist_single 0 i lv) in Hsum_range by lia.
    rewrite fold_left_app in Hsum_range.
    simpl in Hsum_range.
    change (fold_left Z.add (sublist 0 i lv) 0) with (prefix_sum lv i) in Hsum_range.
    rewrite <- H2 in Hsum_range.
    exact (proj1 Hsum_range).
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures; dump_pre_spatial.
  - match goal with
    | Hrange : prefix_sum_product_int_range lv numbers_size0 |- _ =>
        specialize (Hrange (i + 1));
        destruct Hrange as [_ Hproduct_range]; [lia |]
    end.
    unfold prefix_product in Hproduct_range.
    rewrite (sublist_split 0 (i + 1) i lv) in Hproduct_range by lia.
    rewrite (sublist_single 0 i lv) in Hproduct_range by lia.
    rewrite fold_left_app in Hproduct_range.
    simpl in Hproduct_range.
    change (fold_left Z.mul (sublist 0 i lv) 1) with (prefix_product lv i) in Hproduct_range.
    rewrite <- H3 in Hproduct_range.
    exact (proj2 Hproduct_range).
  - match goal with
    | Hrange : prefix_sum_product_int_range lv numbers_size0 |- _ =>
        specialize (Hrange (i + 1));
        destruct Hrange as [_ Hproduct_range]; [lia |]
    end.
    unfold prefix_product in Hproduct_range.
    rewrite (sublist_split 0 (i + 1) i lv) in Hproduct_range by lia.
    rewrite (sublist_single 0 i lv) in Hproduct_range by lia.
    rewrite fold_left_app in Hproduct_range.
    simpl in Hproduct_range.
    change (fold_left Z.mul (sublist 0 i lv) 1) with (prefix_product lv i) in Hproduct_range.
    rewrite <- H3 in Hproduct_range.
    exact (proj1 Hproduct_range).
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.undef_full retval 2).
    rewrite H0, H1.
    cancel (((&("numbers_size"))) # Int |-> numbers_size0).
    cancel (((&("numbers"))) # Ptr |-> numbers0).
    cancel (IntArray.full numbers0 numbers_size0 lv).
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    + unfold prefix_sum.
      simpl.
      reflexivity.
    + unfold prefix_product.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.undef_full out 2).
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    + unfold prefix_sum.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      rewrite fold_left_app.
      simpl.
      change (fold_left Z.add (sublist 0 i lv) 0) with (prefix_sum lv i).
      match goal with
      | Hsum : sum = prefix_sum lv i |- _ => rewrite <- Hsum
      end.
      lia.
    + unfold prefix_product.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      rewrite fold_left_app.
      simpl.
      change (fold_left Z.mul (sublist 0 i lv) 1) with (prefix_product lv i).
      match goal with
      | Hproduct : product = prefix_product lv i |- _ => rewrite <- Hproduct
      end.
      lia.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists sum product.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    sep_apply_l_atomic (IntArray.seg_single out 1 product).
    sep_apply_l_atomic (IntArray.seg_single out 0 sum).
    sep_apply_l_atomic (IntArray.seg_merge_to_full out 0 1 2 (sum :: nil) (product :: nil)).
    + dump_pre_spatial; lia.
    + simpl.
      replace (out + 0 * sizeof(INT)) with out by lia.
      replace (out + 0) with out by lia.
      cancel (IntArray.full out 2 (sum :: product :: nil)).
  - split_pures.
    + dump_pre_spatial.
      exact H4.
    + dump_pre_spatial.
      unfold problem_8_spec.
      split.
      * assert (Hi_len : i = Zlength lv) by lia.
        match goal with
        | Hsum : sum = prefix_sum lv i |- _ => rewrite Hsum
        end.
        rewrite Hi_len.
        unfold prefix_sum.
        rewrite sublist_self by lia.
        reflexivity.
      * assert (Hi_len : i = Zlength lv) by lia.
        match goal with
        | Hproduct : product = prefix_product lv i |- _ => rewrite Hproduct
        end.
        rewrite Hi_len.
        unfold prefix_product.
        rewrite sublist_self by lia.
        reflexivity.
Qed.
