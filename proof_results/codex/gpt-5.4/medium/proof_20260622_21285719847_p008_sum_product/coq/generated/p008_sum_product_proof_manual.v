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
From SimpleC.EE.CAV.proof_20260622_21285719847_p008_sum_product Require Import p008_sum_product_goal.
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
  assert (HlenZ : Zlength lv = numbers_size0) by exact Hlen.
  subst sum.
  assert (Hrange : INT_MIN <= prefix_sum lv (i + 1) <= INT_MAX).
  {
    pose proof H5 (i + 1) as Hi.
    assert (Hbounds : 0 <= i + 1 <= numbers_size0) by lia.
    specialize (Hi Hbounds).
    tauto.
  }
  split_pures.
  - unfold prefix_sum in Hrange.
    dump_pre_spatial.
    rewrite (sublist_split 0 (i + 1) i lv) in Hrange.
    2: lia.
    2: rewrite HlenZ; lia.
    rewrite fold_left_app in Hrange.
    rewrite (sublist_single 0 i lv) in Hrange by (rewrite HlenZ; lia).
    simpl in Hrange.
    exact (proj2 Hrange).
  - unfold prefix_sum in Hrange.
    dump_pre_spatial.
    rewrite (sublist_split 0 (i + 1) i lv) in Hrange.
    2: lia.
    2: rewrite HlenZ; lia.
    rewrite fold_left_app in Hrange.
    rewrite (sublist_single 0 i lv) in Hrange by (rewrite HlenZ; lia).
    simpl in Hrange.
    exact (proj1 Hrange).
Qed. 

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by exact Hlen.
  subst product.
  assert (Hrange : INT_MIN <= prefix_product lv (i + 1) <= INT_MAX).
  {
    pose proof H5 (i + 1) as Hi.
    assert (Hbounds : 0 <= i + 1 <= numbers_size0) by lia.
    specialize (Hi Hbounds).
    tauto.
  }
  split_pures.
  - unfold prefix_product in Hrange.
    dump_pre_spatial.
    rewrite (sublist_split 0 (i + 1) i lv) in Hrange.
    2: lia.
    2: rewrite HlenZ; lia.
    rewrite fold_left_app in Hrange.
    rewrite (sublist_single 0 i lv) in Hrange by (rewrite HlenZ; lia).
    simpl in Hrange.
    exact (proj2 Hrange).
  - unfold prefix_product in Hrange.
    dump_pre_spatial.
    rewrite (sublist_split 0 (i + 1) i lv) in Hrange.
    2: lia.
    2: rewrite HlenZ; lia.
    rewrite fold_left_app in Hrange.
    rewrite (sublist_single 0 i lv) in Hrange by (rewrite HlenZ; lia).
    simpl in Hrange.
    exact (proj1 Hrange).
Qed. 

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  subst numbers_pre numbers_size_pre.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by exact Hlen.
  split_pure_spatial.
  - cancel (IntArray.undef_full retval 2).
    cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel ((( &( "numbers_size" ) )) # Int  |-> numbers_size0).
    cancel ((( &( "numbers" ) )) # Ptr  |-> numbers0).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold prefix_sum, sublist. simpl. reflexivity.
    + dump_pre_spatial. unfold prefix_product, sublist. simpl. reflexivity.
    + dump_pre_spatial. exact H6.
Qed. 

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by (rewrite Zlength_correct; exact Hlen).
  split_pure_spatial.
  - cancel (IntArray.undef_full out 2).
    cancel (IntArray.full numbers0 numbers_size0 lv).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold prefix_sum.
      rewrite H3.
      rewrite (sublist_split 0 (i + 1) i lv).
      2: lia.
      2: rewrite HlenZ; lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by (rewrite HlenZ; lia).
      simpl.
      reflexivity.
    + dump_pre_spatial. unfold prefix_product.
      rewrite H4.
      rewrite (sublist_split 0 (i + 1) i lv).
      2: lia.
      2: rewrite HlenZ; lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by (rewrite HlenZ; lia).
      simpl.
      reflexivity.
    + dump_pre_spatial. exact H5.
Qed. 

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_nat : length lv = Z.to_nat numbers_size0).
  {
    pose proof Hlen as Hlen'.
    rewrite Zlength_correct in Hlen'.
    apply (f_equal Z.to_nat) in Hlen'.
    rewrite Nat2Z.id in Hlen'.
    exact Hlen'.
  }
  Exists sum.
  Exists product.
  rewrite (IntArray.full_unfold out 2 (product :: nil) sum).
  rewrite (IntArray.seg_unfold out 1 2 nil product).
  rewrite (IntArray.seg_empty out 2 2).
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    entailer!.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial.
      unfold problem_8_spec.
      rewrite H3, H4.
      assert (Hi : i = numbers_size0) by lia.
      subst i.
      split.
      * unfold prefix_sum, sublist.
        simpl.
        rewrite firstn_all2.
        2: {
          rewrite Hlen_nat.
          lia.
        }
        reflexivity.
      * unfold prefix_product, sublist.
        simpl.
        rewrite firstn_all2.
        2: {
          rewrite Hlen_nat.
          lia.
        }
        reflexivity.
    + dump_pre_spatial.
      reflexivity.
Qed. 
