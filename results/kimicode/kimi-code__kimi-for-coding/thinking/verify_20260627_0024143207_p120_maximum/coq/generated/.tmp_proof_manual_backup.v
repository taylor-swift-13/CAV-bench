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
From SimpleC.EE.CAV.verify_20260627_0024143207_p120_maximum Require Import p120_maximum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p120_maximum.
Local Open Scope sac.

Lemma proof_of_p120_maximum_entail_wit_1 : p120_maximum_entail_wit_1.
Proof.
  pre_process.
  Exists (nil : list Z).
  simpl.
  split_pure_spatial.
  - rewrite IntArray.seg_empty.
    cancel (IntArray.undef_seg retval 0 arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_2 : p120_maximum_entail_wit_2.
Proof.
  pre_process.
  Exists (app tmp_l_2 (cons (Znth i input_l 0) (nil : list Z))).
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [Hji | Hji].
      * subst j. rewrite Znth_app2; rewrite Zlength_correct; simpl; try lia.
        rewrite Znth_0_cons. reflexivity.
      * assert (0 <= j < i) by lia.
        rewrite Znth_app1; rewrite Zlength_correct; simpl; try lia.
        apply H; lia.
    + lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_3 : p120_maximum_entail_wit_3.
Proof.
  pre_process.
  Exists tmp_l_2 retval.
  split_pure_spatial.
  - assert (i = arr_size_pre) by lia. subst i.
    rewrite IntArray.undef_seg_empty.
    cancel (IntArray.seg tmp 0 arr_size_pre tmp_l_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; try lia.
    intros j Hj. apply H; lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_4 : p120_maximum_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_l_2 sorted_l_2.
  split_pure_spatial.
  - rewrite IntArray.seg_empty.
    rewrite IntArray.undef_full_to_undef_seg.
    cancel (IntArray.undef_seg retval 0 k_pre).
    cancel (IntArray.seg tmp 0 arr_size sorted_l_2).
    cancel (IntArray.full arr arr_size input_l).
  - split_pures; try lia.
    + unfold maximum_output_prefix.
      replace (arr_size_pre - k_pre) with (arr_size_pre - k_pre) by reflexivity.
      rewrite Zsublist_nil by lia.
      reflexivity.
    + rewrite Zlength_sublist' by lia. lia.
    + rewrite Zlength_sublist' by lia. lia.
    + unfold sublist. simpl. rewrite firstn_all2 by lia. reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_5 : p120_maximum_entail_wit_5.
Proof.
  pre_process.
  Exists sorted_full_l_2 sorted_l_2.
  split_pure_spatial.
  - cancel (IntArray.full tmp arr_size_pre sorted_full_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; try lia.
    unfold maximum_output_prefix.
    rewrite (sublist_split (arr_size_pre - k_pre) (arr_size_pre - k_pre + (i + 1)) (arr_size_pre - k_pre + i) sorted_l_2) by lia.
    rewrite (sublist_single (arr_size_pre - k_pre + i) (arr_size_pre - k_pre + i) sorted_l_2) by lia.
    simpl.
    replace (Znth (arr_size_pre - k_pre + i) sorted_l_2 0) with (Znth ((arr_size_pre - k_pre) + i) sorted_l_2 0) by (f_equal; lia).
    rewrite H3.
    reflexivity.
Qed.

Lemma proof_of_p120_maximum_return_wit_1 : p120_maximum_return_wit_1.
Proof.
  pre_process.
  Exists (maximum_output_prefix sorted_l arr_size_pre k_pre k_pre) data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> k_pre).
    assert (i = k_pre) by lia. subst i.
    rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full data_2 0 k_pre (maximum_output_prefix sorted_l arr_size_pre k_pre k_pre)).
    cancel (IntArray.full data_2 k_pre (maximum_output_prefix sorted_l arr_size_pre k_pre k_pre)).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + unfold problem_120_spec.
      split.
      * unfold maximum_output_prefix. rewrite Zlength_sublist' by lia. lia.
      * split.
        -- unfold maximum_output_prefix. apply Sorted_sublist; auto.
           apply Z.le_preorder.
        -- exists (sublist 0 (arr_size_pre - k_pre) sorted_l).
           split.
           ++ rewrite (sublist_split 0 arr_size_pre (arr_size_pre - k_pre) sorted_l) by lia.
              rewrite Permutation_app_comm.
              apply Permutation_refl.
           ++ intros x y Hx Hy.
              apply In_Znth in Hx. destruct Hx as [ix [Hix Hx]].
              apply In_Znth in Hy. destruct Hy as [iy [Hiy Hy]].
              rewrite Hx. rewrite Hy.
              assert (ix < arr_size_pre - k_pre) by (apply Znth_In_range in Hix; lia).
              assert (arr_size_pre - k_pre <= iy) by (apply Znth_In_range in Hiy; lia).
              assert (iy < arr_size_pre) by (apply Znth_In_range in Hiy; lia).
              apply Sorted_Znth in H2; try lia.
              apply H2; lia.
    + unfold maximum_output_prefix. rewrite Zlength_sublist' by lia. lia.
Qed.

Lemma proof_of_p120_maximum_return_wit_2 : p120_maximum_return_wit_2.
Proof.
  pre_process.
  Exists (nil : list Z) retval_2.
  split_pure_spatial.
  - cancel (IntArray.undef_full retval_2 0).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + unfold problem_120_spec. split.
      * simpl. lia.
      * split.
        -- apply Sorted_nil.
        -- exists input_l. split.
           ++ simpl. apply Permutation_refl.
           ++ intros x y Hx Hy. inversion Hx.
    + lia.
Qed.

Lemma proof_of_p120_maximum_partial_solve_wit_10_pure : p120_maximum_partial_solve_wit_10_pure.
Proof.
  pre_process.
  split_pures; try lia.
Qed.
