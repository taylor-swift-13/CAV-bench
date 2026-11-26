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
From SimpleC.EE.CAV.verify_20260615_0133136838_p008_sum_product Require Import p008_sum_product_goal.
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
  Show.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_3 : p008_sum_product_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_4 : p008_sum_product_entail_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by (rewrite Zlength_correct; exact Hlen).
  assert (Hprefix :
            INT_MIN <= prefix_sum lv (i + 1) <= INT_MAX /\
            INT_MIN <= prefix_product lv (i + 1) <= INT_MAX).
  {
    specialize (H4 (i + 1)).
    apply H4; lia.
  }
  destruct Hprefix as [Hsum_range _].
  split_pures.
  dump_pre_spatial.
  split_pures.
  - unfold prefix_sum in H7.
    unfold prefix_sum in Hsum_range.
    rewrite (sublist_split 0 (i + 1) i lv) in Hsum_range by lia.
    rewrite fold_left_app in Hsum_range.
    rewrite (sublist_single 0 i lv) in Hsum_range by lia.
    simpl in Hsum_range.
    rewrite <- H7 in Hsum_range.
    destruct Hsum_range as [_ Hsum_high].
    exact Hsum_high.
  - unfold prefix_sum in H7.
    unfold prefix_sum in Hsum_range.
    rewrite (sublist_split 0 (i + 1) i lv) in Hsum_range by lia.
    rewrite fold_left_app in Hsum_range.
    rewrite (sublist_single 0 i lv) in Hsum_range by lia.
    simpl in Hsum_range.
    rewrite <- H7 in Hsum_range.
    destruct Hsum_range as [Hsum_low _].
    dump_pre_spatial.
    exact Hsum_low.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0) by (rewrite Zlength_correct; exact Hlen).
  assert (Hprefix :
            INT_MIN <= prefix_sum lv (i + 1) <= INT_MAX /\
            INT_MIN <= prefix_product lv (i + 1) <= INT_MAX).
  {
    specialize (H4 (i + 1)).
    apply H4; lia.
  }
  destruct Hprefix as [_ Hprod_range].
  split_pures.
  dump_pre_spatial.
  split_pures.
  - unfold prefix_product in H8.
    unfold prefix_product in Hprod_range.
    rewrite (sublist_split 0 (i + 1) i lv) in Hprod_range by lia.
    rewrite fold_left_app in Hprod_range.
    rewrite (sublist_single 0 i lv) in Hprod_range by lia.
    simpl in Hprod_range.
    rewrite <- H8 in Hprod_range.
    destruct Hprod_range as [_ Hprod_high].
    exact Hprod_high.
  - unfold prefix_product in H8.
    unfold prefix_product in Hprod_range.
    rewrite (sublist_split 0 (i + 1) i lv) in Hprod_range by lia.
    rewrite fold_left_app in Hprod_range.
    rewrite (sublist_single 0 i lv) in Hprod_range by lia.
    simpl in Hprod_range.
    rewrite <- H8 in Hprod_range.
    destruct Hprod_range as [Hprod_low _].
    dump_pre_spatial.
    exact Hprod_low.
Qed.
