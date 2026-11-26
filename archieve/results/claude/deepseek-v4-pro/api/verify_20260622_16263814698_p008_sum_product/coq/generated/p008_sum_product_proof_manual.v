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
From SimpleC.EE.CAV.verify_20260622_16263814698_p008_sum_product Require Import p008_sum_product_goal.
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
  split_pures.
  - sep_apply_l_atomic (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
    Intros_p Hzlen.
    dump_pre_spatial.
    rewrite H7.
    replace (prefix_sum lv i + Znth i lv 0) with (prefix_sum lv (i + 1));
      [| unfold prefix_sum;
         rewrite (sublist_split 0 (i+1) i lv) by lia;
         rewrite (@sublist_single Z 0 i lv) by lia;
         rewrite fold_left_app; simpl; lia].
    assert (Hi_succ : 0 <= i + 1 <= numbers_size_pre) by lia.
    specialize (H4 (i + 1) Hi_succ).
    lia.
  - sep_apply_l_atomic (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
    Intros_p Hzlen.
    dump_pre_spatial.
    rewrite H7.
    replace (prefix_sum lv i + Znth i lv 0) with (prefix_sum lv (i + 1));
      [| unfold prefix_sum;
         rewrite (sublist_split 0 (i+1) i lv) by lia;
         rewrite (@sublist_single Z 0 i lv) by lia;
         rewrite fold_left_app; simpl; lia].
    assert (Hi_succ : 0 <= i + 1 <= numbers_size_pre) by lia.
    specialize (H4 (i + 1) Hi_succ).
    lia.
Qed.

Lemma proof_of_p008_sum_product_safety_wit_6 : p008_sum_product_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - sep_apply_l_atomic (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
    Intros_p Hzlen.
    dump_pre_spatial.
    rewrite H8.
    replace (prefix_product lv i * Znth i lv 0) with (prefix_product lv (i + 1));
      [| unfold prefix_product;
         rewrite (sublist_split 0 (i+1) i lv) by lia;
         rewrite (@sublist_single Z 0 i lv) by lia;
         rewrite fold_left_app; simpl; lia].
    assert (Hi_succ : 0 <= i + 1 <= numbers_size_pre) by lia.
    specialize (H4 (i + 1) Hi_succ).
    lia.
  - sep_apply_l_atomic (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
    Intros_p Hzlen.
    dump_pre_spatial.
    rewrite H8.
    replace (prefix_product lv i * Znth i lv 0) with (prefix_product lv (i + 1));
      [| unfold prefix_product;
         rewrite (sublist_split 0 (i+1) i lv) by lia;
         rewrite (@sublist_single Z 0 i lv) by lia;
         rewrite fold_left_app; simpl; lia].
    assert (Hi_succ : 0 <= i + 1 <= numbers_size_pre) by lia.
    specialize (H4 (i + 1) Hi_succ).
    lia.
Qed.

Lemma proof_of_p008_sum_product_entail_wit_1 : p008_sum_product_entail_wit_1.
Proof.
  pre_process.
  { cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.undef_full retval 2). }
  split_pures.
  { dump_pre_spatial. subst numbers_size_pre. assumption. }
  { dump_pre_spatial. subst numbers_size_pre. assumption. }
  { dump_pre_spatial. assumption. }
  { dump_pre_spatial. assumption. }
  { dump_pre_spatial. lia. }
  { dump_pre_spatial. subst numbers_size_pre. assumption. }
  { dump_pre_spatial. unfold prefix_sum. simpl. lia. }
  { dump_pre_spatial. unfold prefix_product. simpl. lia. }
Qed.

Lemma proof_of_p008_sum_product_entail_wit_2 : p008_sum_product_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.undef_full out 2).
  - split_pures.
    - dump_pre_spatial. assumption.
    - dump_pre_spatial. assumption.
    - dump_pre_spatial. assumption.
    - dump_pre_spatial. assumption.
    - dump_pre_spatial. assumption.
    - dump_pre_spatial. lia.
    - dump_pre_spatial. lia.
    - sep_apply_l_atomic (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
      Intros_p Hzlen.
      dump_pre_spatial.
      rewrite H7.
      replace (prefix_sum lv i + Znth i lv 0) with (prefix_sum lv (i + 1));
        [ reflexivity
        | unfold prefix_sum;
          rewrite (sublist_split 0 (i+1) i lv) by lia;
          rewrite (@sublist_single Z 0 i lv) by lia;
          rewrite fold_left_app; simpl; lia].
    - sep_apply_l_atomic (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
      Intros_p Hzlen.
      dump_pre_spatial.
      rewrite H8.
      replace (prefix_product lv i * Znth i lv 0) with (prefix_product lv (i + 1));
        [ reflexivity
        | unfold prefix_product;
          rewrite (sublist_split 0 (i+1) i lv) by lia;
          rewrite (@sublist_single Z 0 i lv) by lia;
          rewrite fold_left_app; simpl; lia].
    - cancel (IntArray.full numbers_pre numbers_size_pre lv).
      cancel (IntArray.undef_full out 2).
Qed.

Lemma proof_of_p008_sum_product_return_wit_1 : p008_sum_product_return_wit_1.
Proof.
  pre_process.
  Exists sum product.
  split_pures.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures.
    - dump_pre_spatial. assumption.
    - sep_apply_l_atomic (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
      Intros_p Hzlen.
      dump_pre_spatial.
      unfold problem_8_spec.
      assert (i = numbers_size_pre) by lia. subst i.
      split.
      * unfold prefix_sum. rewrite sublist_self by reflexivity. rewrite H7. reflexivity.
      * unfold prefix_product. rewrite sublist_self by reflexivity. rewrite H8. reflexivity.
    - subst numbers_pre. subst numbers_size_pre.
      cancel (IntArray.full numbers0 numbers_size0 lv).
Qed.
