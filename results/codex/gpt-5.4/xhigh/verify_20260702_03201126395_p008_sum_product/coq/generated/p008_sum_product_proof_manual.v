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
From SimpleC.EE.CAV.verify_20260702_03201126395_p008_sum_product Require Import p008_sum_product_goal.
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
  assert (Hsum_step : sum + Znth i lv 0 = prefix_sum lv (i + 1)).
  {
    rewrite H8.
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    reflexivity.
  }
  assert (Hprefix_range := H4 (i + 1)).
  specialize (Hprefix_range ltac:(lia)).
  destruct Hprefix_range as [[Hsum_lower Hsum_upper] _].
  split_pures.
  - dump_pre_spatial.
    rewrite Hsum_step.
    exact Hsum_upper.
  - dump_pre_spatial.
    rewrite Hsum_step.
    exact Hsum_lower.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hproduct_step : product * Znth i lv 0 = prefix_product lv (i + 1)).
  {
    rewrite H9.
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    reflexivity.
  }
  assert (Hprefix_range := H4 (i + 1)).
  specialize (Hprefix_range ltac:(lia)).
  destruct Hprefix_range as [_ [Hproduct_lower Hproduct_upper]].
  split_pures.
  - dump_pre_spatial.
    rewrite Hproduct_step.
    exact Hproduct_upper.
  - dump_pre_spatial.
    rewrite Hproduct_step.
    exact Hproduct_lower.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  subst numbers_pre numbers_size_pre.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prefix_sum.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      unfold prefix_product.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum_step : sum + Znth i lv 0 = prefix_sum lv (i + 1)).
  {
    rewrite H8.
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    reflexivity.
  }
  assert (Hproduct_step : product * Znth i lv 0 = prefix_product lv (i + 1)).
  {
    rewrite H9.
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hsum_step.
    + dump_pre_spatial. exact Hproduct_step.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_3 : p008_sum_product_entail_wit_3.
Proof.
  pre_process.
  sep_apply (IntArray.seg_single out 1 product).
  sep_apply (IntArray.seg_single out 0 sum).
  sep_apply (IntArray.seg_merge_to_seg out 0 1 2 (sum :: nil) (product :: nil)).
  2: {
    lia.
  }
  sep_apply (IntArray.seg_to_full out 0 2 (sum :: product :: nil)).
  replace (out + 0 * sizeof ( INT )) with out by lia.
  replace (2 - 0) with 2 by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (Hi : i = numbers_size0) by lia.
  Exists sum product.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold problem_8_spec.
      split.
      * rewrite H8.
        subst i.
        unfold prefix_sum.
        rewrite <- Hlen.
        unfold sublist.
        simpl.
        rewrite firstn_all2 by lia.
        reflexivity.
      * rewrite H9.
        subst i.
        unfold prefix_product.
        rewrite <- Hlen.
        unfold sublist.
        simpl.
        rewrite firstn_all2 by lia.
        reflexivity.
Qed.
