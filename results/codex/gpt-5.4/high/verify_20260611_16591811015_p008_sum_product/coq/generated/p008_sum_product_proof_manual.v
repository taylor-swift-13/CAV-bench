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
From SimpleC.EE.CAV.verify_20260611_16591811015_p008_sum_product Require Import p008_sum_product_goal.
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
  assert (Hstep : sum + Znth i lv 0 = prefix_sum lv (i + 1)).
  {
    rewrite H8.
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    lia.
  }
  pose proof (H4 (i + 1)) as Hrange.
  assert (0 <= i + 1 <= numbers_size0) by lia.
  specialize (Hrange H10).
  destruct Hrange as [Hrange _].
  rewrite Hstep.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hstep : product * Znth i lv 0 = prefix_product lv (i + 1)).
  {
    rewrite H9.
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    lia.
  }
  pose proof (H4 (i + 1)) as Hrange.
  assert (0 <= i + 1 <= numbers_size0) by lia.
  specialize (Hrange H10).
  destruct Hrange as [_ Hrange].
  rewrite Hstep.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  subst numbers_pre numbers_size_pre.
  split_pure_spatial.
  - cancel (IntArray.undef_full retval 2).
    cancel (&( "numbers_size") # Int |-> numbers_size0).
    cancel (&( "numbers") # Ptr |-> numbers0).
    cancel (IntArray.full numbers0 numbers_size0 lv).
  - split_pures.
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      unfold prefix_sum, sublist.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      unfold prefix_product, sublist.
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
  - split_pures.
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      rewrite H8.
      unfold prefix_sum.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      lia.
    + dump_pre_spatial.
      rewrite H9.
      unfold prefix_product.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      lia.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  Exists sum product.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    sep_apply_l_atomic (IntArray.seg_single out 1 product).
    sep_apply_l_atomic (IntArray.seg_single out 0 sum).
    sep_apply_l_atomic (IntArray.seg_merge_to_seg out 0 1 2 (sum :: nil) (product :: nil)).
    + dump_pre_spatial.
      lia.
    + sep_apply_l_atomic (IntArray.seg_to_full out 0 2 (sum :: product :: nil)).
      replace (out + 0 * sizeof ( INT )) with out by lia.
      replace (2 - 0) with 2 by lia.
      cancel.
  - split_pures.
    + dump_pre_spatial.
      first [assumption | lia].
    + dump_pre_spatial.
      unfold problem_8_spec.
      split.
      * rewrite H8.
        rewrite <- Hlen.
        unfold prefix_sum, sublist.
        simpl.
        rewrite firstn_all2 by lia.
        reflexivity.
      * rewrite H9.
        rewrite <- Hlen.
        unfold prefix_product, sublist.
        simpl.
        rewrite firstn_all2 by lia.
        reflexivity.
Qed.
