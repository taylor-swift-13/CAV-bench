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
From SimpleC.EE.CAV.verify_20260623_21013528654_p008_sum_product Require Import p008_sum_product_goal.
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
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hstep : prefix_sum lv (i + 1) = prefix_sum lv i + Znth i lv 0).
  {
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl. lia.
  }
  match goal with
  | Hrange : prefix_sum_product_int_range lv numbers_size0 |- _ =>
      pose proof (Hrange (i + 1) ltac:(lia)) as [Hsum_range _]
  end.
  split_pures; dump_pre_spatial;
    match goal with
    | Hsum : sum = prefix_sum lv i |- _ =>
        rewrite Hsum; rewrite <- Hstep; lia
    end.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hstep : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
  {
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl. lia.
  }
  match goal with
  | Hrange : prefix_sum_product_int_range lv numbers_size0 |- _ =>
      pose proof (Hrange (i + 1) ltac:(lia)) as [_ Hproduct_range]
  end.
  split_pures; dump_pre_spatial;
    match goal with
    | Hproduct : product = prefix_product lv i |- _ =>
        rewrite Hproduct; rewrite <- Hstep; lia
    end.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  subst numbers0.
  subst numbers_size0.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.undef_full retval 2).
    cancel ((( &( "numbers" ) )) # Ptr  |-> numbers_pre).
    cancel ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      unfold prefix_sum, prefix_product;
      rewrite Zsublist_nil by lia;
      reflexivity.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hsum_step : prefix_sum lv (i + 1) = prefix_sum lv i + Znth i lv 0).
  {
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl. lia.
  }
  assert (Hproduct_step : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
  {
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl. lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.undef_full out 2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  assert (Hsum_full : prefix_sum lv numbers_size0 = fold_left Z.add lv 0).
  {
    unfold prefix_sum.
    rewrite (sublist_self lv numbers_size0) by exact (eq_sym Hlen).
    reflexivity.
  }
  assert (Hproduct_full : prefix_product lv numbers_size0 = fold_left Z.mul lv 1).
  {
    unfold prefix_product.
    rewrite (sublist_self lv numbers_size0) by exact (eq_sym Hlen).
    reflexivity.
  }
  Exists sum product.
  sep_apply (IntArray.seg_single out 1 product).
  sep_apply (IntArray.seg_single out 0 sum).
  sep_apply (IntArray.seg_merge_to_full out 0 (0 + 1) (1 + 1) (sum :: nil) (product :: nil)).
  2: { lia. }
  replace (out + 0 * sizeof (INT)) with out by lia.
  replace (1 + 1 - 0) with 2 by lia.
  change ((sum :: nil) ++ product :: nil) with (sum :: product :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.full out 2 (sum :: product :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_8_spec.
      split.
      * match goal with
        | Hsum : sum = prefix_sum lv numbers_size0 |- _ =>
            rewrite Hsum; exact Hsum_full
        end.
      * match goal with
        | Hproduct : product = prefix_product lv numbers_size0 |- _ =>
            rewrite Hproduct; exact Hproduct_full
        end.
Qed.
