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
From SimpleC.EE.CAV.verify_20260711_18374530137_p008_sum_product Require Import p008_sum_product_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p008_sum_product.
Local Open Scope sac.

(* ----- Local arithmetic facts about the prefix_sum / prefix_product specs ----- *)

Lemma prefix_sum_zero : forall l, prefix_sum l 0 = 0.
Proof. intros. reflexivity. Qed.

Lemma prefix_product_zero : forall l, prefix_product l 0 = 1.
Proof. intros. reflexivity. Qed.

Lemma prefix_sum_step : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  prefix_sum l (i + 1) = prefix_sum l i + Znth i l 0.
Proof.
  intros l i Hi. unfold prefix_sum.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite fold_left_app. simpl. reflexivity.
Qed.

Lemma prefix_product_step : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  prefix_product l (i + 1) = prefix_product l i * Znth i l 0.
Proof.
  intros l i Hi. unfold prefix_product.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite fold_left_app. simpl. reflexivity.
Qed.

Lemma prefix_sum_all : forall (l : list Z),
  prefix_sum l (Zlength l) = fold_left Z.add l 0.
Proof.
  intros l. unfold prefix_sum.
  rewrite (sublist_self l (Zlength l)) by reflexivity.
  reflexivity.
Qed.

Lemma prefix_product_all : forall (l : list Z),
  prefix_product l (Zlength l) = fold_left Z.mul l 1.
Proof.
  intros l. unfold prefix_product.
  rewrite (sublist_self l (Zlength l)) by reflexivity.
  reflexivity.
Qed.

(* ----- Manual proof obligations ----- *)

Lemma proof_of_p008_sum_product_safety_wit_5 : p008_sum_product_safety_wit_5.
Proof.
  pre_process.
  match goal with
  | H : prefix_sum_product_int_range lv numbers_size0 |- _ =>
      unfold prefix_sum_product_int_range in H;
      destruct (H (i + 1) ltac:(lia)) as [Hsr _]
  end.
  pose proof (prefix_sum_step lv i ltac:(lia)) as Hstep.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  match goal with
  | H : prefix_sum_product_int_range lv numbers_size0 |- _ =>
      unfold prefix_sum_product_int_range in H;
      destruct (H (i + 1) ltac:(lia)) as [_ Hpr]
  end.
  assert (Heq : product * Znth i lv 0 = prefix_product lv (i + 1)).
  { pose proof (prefix_product_step lv i ltac:(lia)) as Hstep.
    rewrite Hstep.
    match goal with H : product = prefix_product lv i |- _ => rewrite H end.
    reflexivity. }
  split_pures.
  - dump_pre_spatial. rewrite Heq. lia.
  - dump_pre_spatial. rewrite Heq. lia.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlen.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try lia; try assumption;
      try (rewrite prefix_sum_zero; reflexivity);
      try (rewrite prefix_product_zero; reflexivity).
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  subst sum product.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try lia; try assumption;
      try (rewrite (prefix_sum_step lv i ltac:(lia)); reflexivity);
      try (rewrite (prefix_product_step lv i ltac:(lia)); reflexivity).
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  Exists sum product.
  sep_apply (IntArray.seg_single out 0 sum).
  sep_apply (IntArray.seg_single out 1 product).
  replace (0 + 1) with 1 by lia.
  replace (1 + 1) with 2 by lia.
  sep_apply (IntArray.seg_merge_to_seg out 0 1 2 (sum :: nil) (product :: nil)).
  2: { lia. }
  cbn [app].
  sep_apply (IntArray.seg_to_full out 0 2 (sum :: product :: nil)).
  replace (out + 0 * sizeof ( INT )) with out by lia.
  replace (2 - 0) with 2 by lia.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_8_spec.
      assert (Hi : i = Zlength lv) by lia.
      split.
      * match goal with H : sum = prefix_sum lv i |- _ => rewrite H end.
        rewrite Hi. apply prefix_sum_all.
      * match goal with H : product = prefix_product lv i |- _ => rewrite H end.
        rewrite Hi. apply prefix_product_all.
Qed.
