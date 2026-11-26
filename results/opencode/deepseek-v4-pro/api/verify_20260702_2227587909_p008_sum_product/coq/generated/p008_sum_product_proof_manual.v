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
From SimpleC.EE.CAV.verify_20260702_2227587909_p008_sum_product Require Import p008_sum_product_goal.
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
  rewrite H0, H1.
  unfold prefix_sum, prefix_product.
  rewrite (Zsublist_nil lv 0 0) by lia.
  simpl.
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold prefix_sum_product_int_range. exact H6.
    + dump_pre_spatial. exact H.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hzlen.
  split_pures.
  rename H into Hilt.
  rename H0 into Hi0.
  rename H1 into Hile.
  rename H2 into Hsum_eq.
  rename H3 into Hprod_eq.
  rename H4 into Hrange.
  rename H5 into Hout_ne_0.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Hsum_eq.
      unfold prefix_sum.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      lia.
    + dump_pre_spatial.
      rewrite Hprod_eq.
      unfold prefix_product.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite fold_left_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      lia.
    + dump_pre_spatial. unfold prefix_sum_product_int_range. exact Hrange.
    + dump_pre_spatial. exact Hout_ne_0.
Qed.

Lemma prefix_sum_step_lemma :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    prefix_sum l (i + 1) = prefix_sum l i + Znth i l 0.
Proof.
  intros.
  unfold prefix_sum.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite fold_left_app.
  rewrite (sublist_single 0 i l) by lia.
  simpl.
  lia.
Qed.

Lemma prefix_product_step_lemma :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    prefix_product l (i + 1) = prefix_product l i * Znth i l 0.
Proof.
  intros.
  unfold prefix_product.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite fold_left_app.
  rewrite (sublist_single 0 i l) by lia.
  simpl.
  lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hzlen.
  rename H into Hilt.
  rename H0 into Hi0.
  rename H1 into Hile.
  rename H2 into Hsum_eq.
  rename H3 into Hprod_eq.
  rename H4 into Hrange.
  unfold prefix_sum_product_int_range in Hrange.
  assert (Hi1 : 0 <= i + 1 <= numbers_size0) by lia.
  specialize (Hrange (i + 1) Hi1) as [Hsum_bound _].
  rewrite prefix_sum_step_lemma in Hsum_bound by lia.
  rewrite <- Hsum_eq in Hsum_bound.
  entailer!.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hzlen.
  rename H into Hilt.
  rename H0 into Hi0.
  rename H1 into Hile.
  rename H2 into Hsum_eq.
  rename H3 into Hprod_eq.
  rename H4 into Hrange.
  unfold prefix_sum_product_int_range in Hrange.
  assert (Hi1 : 0 <= i + 1 <= numbers_size0) by lia.
  specialize (Hrange (i + 1) Hi1) as [_ Hprod_bound].
  rewrite prefix_product_step_lemma in Hprod_bound by lia.
  rewrite <- Hprod_eq in Hprod_bound.
  entailer!.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hzlen.
  rename H into Hige.
  rename H0 into Hi0.
  rename H1 into Hile.
  rename H2 into Hsum_eq.
  rename H3 into Hprod_eq.
  rename H4 into Hrange.
  rename H5 into Hout_ne_0.
  Exists sum product.
  compute [IntArray.full store_array store_array_rec].
  split_pure_spatial.
  { rewrite Z.add_0_l. rewrite Z.mul_0_l, Z.mul_1_l. cancel. }
  { split_pures.
    - apply dump_spatial_left. exact Hout_ne_0.
    - apply dump_spatial_left.
      unfold problem_8_spec.
      split.
      assert (Hi : i = numbers_size0) by lia.
      subst i.
      rewrite Hsum_eq.
      unfold prefix_sum.
      rewrite (sublist_self (A:=Z) lv numbers_size0) by (symmetry; exact Hzlen).
      reflexivity.
      assert (Hi : i = numbers_size0) by lia.
      subst i.
      rewrite Hprod_eq.
      unfold prefix_product.
      rewrite (sublist_self (A:=Z) lv numbers_size0) by (symmetry; exact Hzlen).
      reflexivity. }
Qed.
