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
From SimpleC.EE.CAV.verify_20260609_0002333235_p008_sum_product Require Import p008_sum_product_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p008_sum_product.
Local Open Scope sac.

Lemma proof_of_p008_sum_product_safety_wit_4 : p008_sum_product_safety_wit_4.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum_step : prefix_sum lv (i + 1) = prefix_sum lv i + Znth i lv 0).
  {
    unfold prefix_sum.
    assert (Hsplit : sublist 0 (i + 1) lv = sublist 0 i lv ++ sublist i (i + 1) lv).
    { apply sublist_split; lia. }
    rewrite Hsplit.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (rewrite Hlen; lia).
    simpl.
    lia.
  }
  assert (Hprod_step : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
  {
    unfold prefix_product.
    assert (Hsplit : sublist 0 (i + 1) lv = sublist 0 i lv ++ sublist i (i + 1) lv).
    { apply sublist_split; lia. }
    rewrite Hsplit.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (rewrite Hlen; lia).
    simpl.
    lia.
  }
  assert (Hrange : INT_MIN <= prefix_sum lv (i + 1) <= INT_MAX /\
                   INT_MIN <= prefix_product lv (i + 1) <= INT_MAX).
  {
    apply H6.
    lia.
  }
  destruct Hrange as [[Hsum_low Hsum_high] [Hprod_low Hprod_high]].
  split_pures.
  - rewrite H3.
    dump_pre_spatial.
    rewrite <- Hsum_step.
    exact Hsum_high.
  - dump_pre_spatial.
    rewrite H3.
    rewrite <- Hsum_step.
    exact Hsum_low.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum_step : prefix_sum lv (i + 1) = prefix_sum lv i + Znth i lv 0).
  {
    unfold prefix_sum.
    assert (Hsplit : sublist 0 (i + 1) lv = sublist 0 i lv ++ sublist i (i + 1) lv).
    { apply sublist_split; lia. }
    rewrite Hsplit.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (rewrite Hlen; lia).
    simpl.
    lia.
  }
  assert (Hprod_step : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
  {
    unfold prefix_product.
    assert (Hsplit : sublist 0 (i + 1) lv = sublist 0 i lv ++ sublist i (i + 1) lv).
    { apply sublist_split; lia. }
    rewrite Hsplit.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (rewrite Hlen; lia).
    simpl.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H3. rewrite <- Hsum_step. reflexivity.
    + dump_pre_spatial. rewrite H4. rewrite <- Hprod_step. reflexivity.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  Exists sum product.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - dump_pre_spatial.
    assert (Hi : i = numbers_size_pre) by lia.
    subst i.
    unfold problem_8_spec.
    split.
    + rewrite H3.
      unfold prefix_sum.
      rewrite (sublist_self lv numbers_size_pre) by exact (eq_sym Hlen).
      reflexivity.
    + rewrite H4.
      unfold prefix_product.
      rewrite (sublist_self lv numbers_size_pre) by exact (eq_sym Hlen).
      reflexivity.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hprod_step : prefix_product lv (i + 1) = prefix_product lv i * Znth i lv 0).
  {
    unfold prefix_product.
    assert (Hsplit : sublist 0 (i + 1) lv = sublist 0 i lv ++ sublist i (i + 1) lv).
    { apply sublist_split; lia. }
    rewrite Hsplit.
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (rewrite Hlen; lia).
    simpl.
    lia.
  }
  assert (Hrange : INT_MIN <= prefix_sum lv (i + 1) <= INT_MAX /\
                   INT_MIN <= prefix_product lv (i + 1) <= INT_MAX).
  {
    apply H6.
    lia.
  }
  destruct Hrange as [[Hsum_low Hsum_high] [Hprod_low Hprod_high]].
  split_pures.
  - rewrite H4.
    dump_pre_spatial.
    rewrite <- Hprod_step.
    exact Hprod_high.
  - dump_pre_spatial.
    rewrite H4.
    rewrite <- Hprod_step.
    exact Hprod_low.
Qed.
