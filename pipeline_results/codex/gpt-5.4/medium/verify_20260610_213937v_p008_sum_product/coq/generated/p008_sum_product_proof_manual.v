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
From SimpleC.EE.CAV.verify_20260610_213937v_p008_sum_product Require Import p008_sum_product_goal.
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
  assert (Hfull : l = sublist 0 numbers_size_pre l).
  {
    rewrite <- Hlen.
    unfold sublist.
    simpl.
    rewrite firstn_all2 by (rewrite Zlength_correct; lia).
    reflexivity.
  }
  assert (Hsplit : l = sublist 0 (i + 1) l ++ sublist (i + 1) numbers_size_pre l).
  {
    rewrite Hfull at 1.
    rewrite (sublist_split 0 numbers_size_pre (i + 1) l) by lia.
    reflexivity.
  }
  pose proof (H3 (sublist 0 (i + 1) l) (sublist (i + 1) numbers_size_pre l) Hsplit) as Hprefix.
  destruct Hprefix as [[Hsum_lo Hsum_hi] _].
  assert (Hsum_step : sum + Znth i l 0 = sum_list (sublist 0 (i + 1) l)).
  {
    rewrite H4.
    unfold sum_list.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite fold_left_app.
    simpl.
    lia.
  }
  split_pures.
  - rewrite Hsum_step.
    dump_pre_spatial.
    exact Hsum_hi.
  - rewrite Hsum_step.
    dump_pre_spatial.
    exact Hsum_lo.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hfull : l = sublist 0 numbers_size_pre l).
  {
    rewrite <- Hlen.
    unfold sublist.
    simpl.
    rewrite firstn_all2 by (rewrite Zlength_correct; lia).
    reflexivity.
  }
  assert (Hsplit : l = sublist 0 (i + 1) l ++ sublist (i + 1) numbers_size_pre l).
  {
    rewrite Hfull at 1.
    rewrite (sublist_split 0 numbers_size_pre (i + 1) l) by lia.
    reflexivity.
  }
  pose proof (H3 (sublist 0 (i + 1) l) (sublist (i + 1) numbers_size_pre l) Hsplit) as Hprefix.
  destruct Hprefix as [_ [Hprod_lo Hprod_hi]].
  assert (Hprod_step : product * Znth i l 0 = product_list (sublist 0 (i + 1) l)).
  {
    rewrite H5.
    unfold product_list.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite fold_left_app.
    simpl.
    lia.
  }
  split_pures.
  - rewrite Hprod_step.
    dump_pre_spatial.
    exact Hprod_hi.
  - rewrite Hprod_step.
    dump_pre_spatial.
    exact Hprod_lo.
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
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.undef_full out 2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + rewrite H4.
      unfold sum_list.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite fold_left_app.
      simpl.
      dump_pre_spatial.
      lia.
    + rewrite H5.
      unfold product_list.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite fold_left_app.
      simpl.
      dump_pre_spatial.
      lia.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  assert (Hfull : sublist 0 numbers_size_pre l = l).
  {
    rewrite <- Hlen.
    unfold sublist.
    simpl.
    rewrite firstn_all2 by (rewrite Zlength_correct; lia).
    reflexivity.
  }
  rewrite H4.
  rewrite H5.
  rewrite Hfull.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    sep_apply (IntArray.seg_single out 0 (sum_list l)).
    sep_apply (IntArray.seg_single out 1 (product_list l)).
    rewrite (logic_equiv_sepcon_comm
      (IntArray.seg out 1 2 (product_list l :: nil))
      (IntArray.seg out 0 1 (sum_list l :: nil))).
    sep_apply (IntArray.seg_merge_to_full out 0 1 2 (sum_list l :: nil) (product_list l :: nil)).
    + replace (out + 0 * sizeof (INT)) with out by lia.
      replace (2 - 0) with 2 by lia.
      simpl.
      cancel.
    + lia.
  - dump_pre_spatial.
    exact H6.
Qed.
