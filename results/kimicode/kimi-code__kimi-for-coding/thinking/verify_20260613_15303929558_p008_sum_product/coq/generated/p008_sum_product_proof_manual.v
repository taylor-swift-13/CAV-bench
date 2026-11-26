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
From SimpleC.EE.CAV.verify_20260613_15303929558_p008_sum_product Require Import p008_sum_product_goal.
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
  unfold p008_sum_product_safety_wit_5.
  intros.
  Intros.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by exact Hlen.
  assert (Hstep : prefix_sum lv (i + 1) = prefix_sum lv i + Znth i lv 0).
  {
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite (sublist_single 0 i lv) by lia.
    rewrite fold_left_app.
    simpl.
    lia.
  }
  assert (Hrange : INT_MIN <= prefix_sum lv (i + 1) <= INT_MAX /\ INT_MIN <= prefix_product lv (i + 1) <= INT_MAX).
  { apply (H3 (i + 1)). lia. }
  rewrite Hstep in Hrange.
  rewrite <- H4 in Hrange.
  split_pures.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  unfold p008_sum_product_safety_wit_6.
  intros.
  Intros.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by exact Hlen.
  assert (Hstep : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
  {
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite (sublist_single 0 i lv) by lia.
    rewrite fold_left_app.
    simpl.
    lia.
  }
  assert (Hrange : INT_MIN <= prefix_sum lv (i + 1) <= INT_MAX /\ INT_MIN <= prefix_product lv (i + 1) <= INT_MAX).
  { apply (H3 (i + 1)). lia. }
  rewrite Hstep in Hrange.
  rewrite <- H5 in Hrange.
  split_pures.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst; entailer!.
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. unfold prefix_sum. simpl. reflexivity.
    + dump_pre_spatial. unfold prefix_product. simpl. reflexivity.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by exact Hlen.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold prefix_sum.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      rewrite fold_left_app.
      simpl.
      rewrite H4.
      reflexivity.
    + dump_pre_spatial.
      unfold prefix_product.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite (sublist_single 0 i lv) by lia.
      rewrite fold_left_app.
      simpl.
      rewrite H5.
      reflexivity.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  Exists sum product.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by exact Hlen.
  assert (Hi : i = numbers_size0) by lia.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    sep_apply_r_atomic (proj2 (IntArray.full_unfold out 2 (cons product nil) sum)).
    cancel (((out + (0 * sizeof(INT))) # Int |-> sum)).
    sep_apply_r_atomic (proj2 (IntArray.seg_unfold out 1 2 nil product)).
    cancel (((out + (1 * sizeof(INT))) # Int |-> product)).
    sep_apply_r_atomic (proj2 (IntArray.seg_empty out 2 2)).
    entailer!.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial.
      unfold problem_8_spec.
      rewrite Hi in H4, H5.
      rewrite H4, H5.
      split; unfold prefix_sum, prefix_product;
        try rewrite (sublist_self lv numbers_size0) by (symmetry; exact HlenZ);
        reflexivity.
Qed.
