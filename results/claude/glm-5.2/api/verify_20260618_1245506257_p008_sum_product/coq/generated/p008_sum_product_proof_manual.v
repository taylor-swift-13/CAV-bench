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
From SimpleC.EE.CAV.verify_20260618_1245506257_p008_sum_product Require Import p008_sum_product_goal.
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
  assert (Hstep : 0 <= i + 1 <= numbers_size0) by lia.
  pose proof H4 (i + 1) Hstep as [Hsum _].
  rewrite H5.
  unfold prefix_sum in Hsum.
  rewrite (sublist_split 0 (i + 1) i lv) in Hsum by (try rewrite Hlen; lia).
  rewrite (sublist_single 0 i lv) in Hsum by (rewrite Hlen; lia).
  rewrite fold_left_app in Hsum.
  simpl in Hsum.
  unfold prefix_sum.
  entailer!.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hstep : 0 <= i + 1 <= numbers_size0) by lia.
  pose proof H4 (i + 1) Hstep as [_ Hprod].
  rewrite H6.
  unfold prefix_product in Hprod.
  rewrite (sublist_split 0 (i + 1) i lv) in Hprod by (try rewrite Hlen; lia).
  rewrite (sublist_single 0 i lv) in Hprod by (rewrite Hlen; lia).
  rewrite fold_left_app in Hprod.
  simpl in Hprod.
  unfold prefix_product.
  entailer!.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H0, H1.
    cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.undef_full retval 2).
    cancel ((( &( "numbers" ) )) # Ptr |-> numbers0).
    cancel ((( &( "numbers_size" ) )) # Int |-> numbers_size0).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold prefix_sum, sublist. simpl. reflexivity.
    + unfold prefix_product, sublist. simpl. reflexivity.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.undef_full out 2).
  - prop_apply IntArray.full_Zlength.
    Intros_p Hlen.
    split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite H5.
      unfold prefix_sum.
      rewrite (sublist_split 0 (i + 1) i lv) by (try rewrite Hlen; lia).
      rewrite (sublist_single 0 i lv) by (rewrite Hlen; lia).
      rewrite fold_left_app.
      simpl. lia.
    + rewrite H6.
      unfold prefix_product.
      rewrite (sublist_split 0 (i + 1) i lv) by (try rewrite Hlen; lia).
      rewrite (sublist_single 0 i lv) by (rewrite Hlen; lia).
      rewrite fold_left_app.
      simpl. lia.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  Exists (prefix_sum lv i) (prefix_product lv i).
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  split_pure_spatial.
  - rewrite H5. rewrite H6.
    cancel (IntArray.full numbers0 numbers_size0 lv).
    unfold IntArray.full, store_array.
    simpl store_array_rec.
    rewrite sizeof_int.
    replace (out + 0) with (out + 0 * 4) by lia.
    replace (out + 4) with (out + 1 * 4) by lia.
    cancel ((out + 0 * 4) # Int |-> prefix_sum lv numbers_size0).
    cancel ((out + 1 * 4) # Int |-> prefix_product lv numbers_size0).
    entailer!.
  - split_pures; dump_pre_spatial; try lia.
    + unfold problem_8_spec.
      unfold prefix_sum, prefix_product.
      rewrite sublist_self by lia.
      tauto.
Qed.
