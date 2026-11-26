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
From SimpleC.EE.CAV.verify_20260712_02031016903_p008_sum_product Require Import p008_sum_product_goal.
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
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0).
  { rewrite Zlength_correct. rewrite Hlen. reflexivity. }
  unfold prefix_sum_product_int_range in H3.
  assert (Hi1 : 0 <= i + 1 <= numbers_size0) by Psatz.lia.
  destruct (H3 (i + 1) Hi1) as [[Hps_lo Hps_hi] _].
  assert (Hps_eq : prefix_sum lv (i + 1) = sum + Znth i lv 0).
  {
    rewrite H6.
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by (try rewrite HlenZ; Psatz.lia).
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (try rewrite HlenZ; Psatz.lia).
    simpl. reflexivity.
  }
  rewrite Hps_eq in Hps_lo, Hps_hi.
  split_pures.
  dump_pre_spatial. Psatz.lia.
  dump_pre_spatial. Psatz.lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0).
  { rewrite Zlength_correct. rewrite Hlen. reflexivity. }
  unfold prefix_sum_product_int_range in H3.
  assert (Hi1 : 0 <= i + 1 <= numbers_size0) by Psatz.lia.
  destruct (H3 (i + 1) Hi1) as [_ [Hpp_lo Hpp_hi]].
  assert (Hpp_eq : prefix_product lv (i + 1) = product * Znth i lv 0).
  {
    rewrite H7.
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by (try rewrite HlenZ; Psatz.lia).
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (try rewrite HlenZ; Psatz.lia).
    simpl. reflexivity.
  }
  rewrite Hpp_eq in Hpp_lo, Hpp_hi.
  split_pures.
  dump_pre_spatial. Psatz.lia.
  dump_pre_spatial. Psatz.lia.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  rewrite H1.
  split_pure_spatial.
  cancel.
  split_pures.
  all: dump_pre_spatial.
  reflexivity.
  exact H5.
  exact H6.
  Psatz.lia.
  exact H2.
  unfold prefix_sum, sublist; simpl; reflexivity.
  unfold prefix_product, sublist; simpl; reflexivity.
  Psatz.lia.
  Psatz.lia.
  Psatz.lia.
  Psatz.lia.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0).
  { rewrite Zlength_correct. rewrite Hlen. reflexivity. }
  unfold prefix_sum_product_int_range in H3.
  assert (Hi1 : 0 <= i + 1 <= numbers_size0) by Psatz.lia.
  destruct (H3 (i + 1) Hi1) as [[Hps_lo Hps_hi] [Hpp_lo Hpp_hi]].
  assert (Hps_eq : prefix_sum lv (i + 1) = sum + Znth i lv 0).
  {
    rewrite H6.
    unfold prefix_sum.
    rewrite (sublist_split 0 (i + 1) i lv) by (try rewrite HlenZ; Psatz.lia).
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (try rewrite HlenZ; Psatz.lia).
    simpl. reflexivity.
  }
  assert (Hpp_eq : prefix_product lv (i + 1) = product * Znth i lv 0).
  {
    rewrite H7.
    unfold prefix_product.
    rewrite (sublist_split 0 (i + 1) i lv) by (try rewrite HlenZ; Psatz.lia).
    rewrite fold_left_app.
    rewrite (sublist_single 0 i lv) by (try rewrite HlenZ; Psatz.lia).
    simpl. reflexivity.
  }
  rewrite Hps_eq in Hps_lo, Hps_hi.
  rewrite Hpp_eq in Hpp_lo, Hpp_hi.
  rewrite H1.
  split_pure_spatial.
  cancel.
  split_pures.
  all: dump_pre_spatial.
  reflexivity.
  exact H2.
  exact H3.
  exact H4.
  Psatz.lia.
  Psatz.lia.
  exact Hps_eq.
  exact Hpp_eq.
  Psatz.lia.
  Psatz.lia.
  Psatz.lia.
  Psatz.lia.
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  assert (HlenZ : Zlength lv = numbers_size0).
  { rewrite Zlength_correct. rewrite Hlen. reflexivity. }
  assert (Hi_eq : i = numbers_size0) by Psatz.lia.
  subst i.
  rewrite H0.
  split_pure_spatial.
  cancel.
  exists sum, product.
  split_pures.
  all: dump_pre_spatial.
  (* out <> 0 *)
  exact H7.
  (* problem_8_spec lv sum product *)
  unfold problem_8_spec.
  split.
  rewrite H6. unfold prefix_sum. rewrite sublist_same by (try rewrite HlenZ; Psatz.lia). reflexivity.
  rewrite H7. unfold prefix_product. rewrite sublist_same by (try rewrite HlenZ; Psatz.lia). reflexivity.
  (* IntArray.full numbers0 numbers_size0 lv *)
  exact H7.
  (* IntArray.full out 2 (cons sum (cons product nil)) *)
  cancel.
Qed.
