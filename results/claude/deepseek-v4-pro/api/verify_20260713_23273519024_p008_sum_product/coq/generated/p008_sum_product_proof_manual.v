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
From SimpleC.EE.CAV.verify_20260713_23273519024_p008_sum_product Require Import p008_sum_product_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p008_sum_product.
Local Open Scope sac.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H0, H1. cancel (IntArray.full numbers0 numbers_size0 lv). cancel (IntArray.undef_full retval 2). cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. unfold prefix_sum, sublist. simpl. reflexivity.
    + dump_pre_spatial. unfold prefix_product, sublist. simpl. reflexivity.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H5.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv). cancel (IntArray.undef_full out 2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial.
      rewrite H3.
      unfold prefix_sum.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      rewrite fold_left_app.
      simpl. lia.
    + dump_pre_spatial.
      rewrite H4.
      unfold prefix_product.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      rewrite fold_left_app.
      simpl. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hpre : 0 <= i + 1 <= numbers_size0) by lia.
  pose proof (H5 (i + 1) Hpre) as [Hlo Hhi].
  assert (Hsum_eq : prefix_sum lv (i + 1) = sum + Znth i lv 0).
  { rewrite H3.
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite (sublist_single 0 i lv) by lia.
    rewrite fold_left_app.
    simpl. lia. }
  rewrite Hsum_eq in Hlo.
  destruct Hlo as [Hlo1 Hlo2].
  split_pures.
  - dump_pre_spatial. exact Hlo2.
  - dump_pre_spatial. exact Hlo1.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hpre : 0 <= i + 1 <= numbers_size0) by lia.
  pose proof (H5 (i + 1) Hpre) as [Hlo Hhi].
  assert (Hprod_eq : prefix_product lv (i + 1) = product * Znth i lv 0).
  { rewrite H4.
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite (sublist_single 0 i lv) by lia.
    rewrite fold_left_app.
    simpl. lia. }
  rewrite Hprod_eq in Hhi.
  destruct Hhi as [Hhi1 Hhi2].
  split_pures.
  - dump_pre_spatial. exact Hhi2.
  - dump_pre_spatial. exact Hhi1.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  simpl.
  exists sum, product.
  simpl.
  unfold andp.
  split.
  - simpl. exact H2.
  - unfold andp.
    split.
    + simpl.
      unfold problem_8_spec.
      rewrite H3, H4.
      assert (Hlen_nat : (Z.to_nat numbers_size0 >= length lv)%nat).
      { rewrite Zlength_correct in Hlen. lia. }
      split.
      * unfold prefix_sum, sublist.
        rewrite firstn_all2 by exact Hlen_nat.
        reflexivity.
      * unfold prefix_product, sublist.
        rewrite firstn_all2 by exact Hlen_nat.
        reflexivity.
    + cbv [IntArray.full store_int] in H7.
      cbv [IntArray.full store_int].
      unfold store_array, store_array_rec.
      simpl.
      apply H7.
Qed. 

