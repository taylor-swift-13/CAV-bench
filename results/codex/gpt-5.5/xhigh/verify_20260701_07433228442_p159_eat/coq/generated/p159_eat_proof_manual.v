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
From SimpleC.EE.CAV.verify_20260701_07433228442_p159_eat Require Import p159_eat_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p159_eat.
Local Open Scope sac.

Lemma proof_of_p159_eat_safety_wit_6 : p159_eat_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold problem_159_pre in *; int_auto.
Qed.

Lemma proof_of_p159_eat_safety_wit_10 : p159_eat_safety_wit_10.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold problem_159_pre in *; int_auto.
Qed.

Lemma proof_of_p159_eat_safety_wit_12 : p159_eat_safety_wit_12.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    unfold problem_159_pre in *; int_auto.
Qed.

Lemma proof_of_p159_eat_return_wit_1 : p159_eat_return_wit_1.
Proof.
  pre_process.
  Exists ((number_pre + need_pre) :: (remaining_pre - need_pre) :: nil) 2 retval_2.
  split_pure_spatial.
  - sep_apply (IntArray.seg_single retval_2 0 (number_pre + need_pre)).
    sep_apply (IntArray.seg_to_full retval_2 0 1 ((number_pre + need_pre) :: nil)).
    sep_apply (IntArray.seg_single retval_2 1 (remaining_pre - need_pre)).
    sep_apply (IntArray.seg_to_full retval_2 1 2 ((remaining_pre - need_pre) :: nil)).
    replace (retval_2 + 0 * sizeof ( INT )) with retval_2 by lia.
    change ((number_pre + need_pre) :: (remaining_pre - need_pre) :: nil)
      with (((number_pre + need_pre) :: nil) ++
            ((remaining_pre - need_pre) :: nil)).
    sep_apply_r_atomic (IntArray.full_merge_to_full retval_2 1 2
                          ((number_pre + need_pre) :: nil)
                          ((remaining_pre - need_pre) :: nil)).
    + dump_pre_spatial. lia.
    + change (2 - 1) with 1.
      change (1 - 0) with 1.
      cancel (IntArray.full retval_2 1 ((number_pre + need_pre) :: nil)).
      cancel (IntArray.full (retval_2 + 1 * sizeof ( INT )) 1
                ((remaining_pre - need_pre) :: nil)).
      cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
      cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 2).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_cons, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      unfold problem_159_spec.
      left.
      split; [lia | reflexivity].
Qed.

Lemma proof_of_p159_eat_return_wit_2 : p159_eat_return_wit_2.
Proof.
  pre_process.
  Exists ((number_pre + remaining_pre) :: 0 :: nil) 2 retval_2.
  split_pure_spatial.
  - sep_apply (IntArray.seg_single retval_2 0 (number_pre + remaining_pre)).
    sep_apply (IntArray.seg_to_full retval_2 0 1 ((number_pre + remaining_pre) :: nil)).
    sep_apply (IntArray.seg_single retval_2 1 0).
    sep_apply (IntArray.seg_to_full retval_2 1 2 (0 :: nil)).
    replace (retval_2 + 0 * sizeof ( INT )) with retval_2 by lia.
    change ((number_pre + remaining_pre) :: 0 :: nil)
      with (((number_pre + remaining_pre) :: nil) ++ (0 :: nil)).
    sep_apply_r_atomic (IntArray.full_merge_to_full retval_2 1 2
                          ((number_pre + remaining_pre) :: nil)
                          (0 :: nil)).
    + dump_pre_spatial. lia.
    + change (2 - 1) with 1.
      change (1 - 0) with 1.
      cancel (IntArray.full retval_2 1 ((number_pre + remaining_pre) :: nil)).
      cancel (IntArray.full (retval_2 + 1 * sizeof ( INT )) 1 (0 :: nil)).
      cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
      cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 2).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_cons, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      unfold problem_159_spec.
      right.
      split; [lia | reflexivity].
Qed.
