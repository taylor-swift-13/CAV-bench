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
From SimpleC.EE.CAV.verify_20260803_23070226055_p159_eat Require Import p159_eat_goal.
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
  split_pures.
  - dump_pre_spatial.
    unfold problem_159_pre in H3.
    destruct H3 as [[Hnlo Hnhi] [[Hneedlo Hneedhi] [Hremlo Hremhi]]].
    lia.
  - dump_pre_spatial.
    unfold problem_159_pre in H3.
    destruct H3 as [[Hnlo Hnhi] [[Hneedlo Hneedhi] [Hremlo Hremhi]]].
    lia.
Qed.

Lemma proof_of_p159_eat_safety_wit_10 : p159_eat_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_159_pre in H3.
    destruct H3 as [[Hnlo Hnhi] [[Hneedlo Hneedhi] [Hremlo Hremhi]]].
    lia.
  - dump_pre_spatial.
    unfold problem_159_pre in H3.
    destruct H3 as [[Hnlo Hnhi] [[Hneedlo Hneedhi] [Hremlo Hremhi]]].
    lia.
Qed.

Lemma proof_of_p159_eat_safety_wit_12 : p159_eat_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_159_pre in H3.
    destruct H3 as [[Hnlo Hnhi] [[Hneedlo Hneedhi] [Hremlo Hremhi]]].
    lia.
  - dump_pre_spatial.
    unfold problem_159_pre in H3.
    destruct H3 as [[Hnlo Hnhi] [[Hneedlo Hneedhi] [Hremlo Hremhi]]].
    lia.
Qed.

Lemma proof_of_p159_eat_return_wit_1 : p159_eat_return_wit_1.
Proof.
  pre_process.
  Exists ((number_pre + need_pre) :: (remaining_pre - need_pre) :: nil).
  Exists 2.
  Exists retval_2.
  sep_apply (IntArray.seg_single retval_2 0 (number_pre + need_pre)).
  sep_apply (IntArray.seg_single retval_2 1 (remaining_pre - need_pre)).
  replace (0 + 1) with 1 by lia.
  replace (1 + 1) with 2 by lia.
  rewrite (logic_equiv_sepcon_comm (IntArray.seg retval_2 1 2 (remaining_pre - need_pre :: nil))).
  rewrite <- (logic_equiv_sepcon_assoc _ _ _).
  sep_apply (IntArray.seg_merge_to_seg retval_2 0 1 2
    ((number_pre + need_pre) :: nil) ((remaining_pre - need_pre) :: nil)).
  2: { lia. }
  sep_apply (IntArray.seg_to_full retval_2 0 2
    ((number_pre + need_pre) :: (remaining_pre - need_pre) :: nil)).
  replace (retval_2 + 0 * sizeof(INT)) with retval_2 by lia.
  replace (2 - 0) with 2 by lia.
  split_pure_spatial.
  - cancel (&((retval) # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&((retval) # "<anonymous struct>" ->ₛ "size") # Int |-> 2).
    cancel (IntArray.full retval_2 2
      ((number_pre + need_pre) :: (remaining_pre - need_pre) :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      compute. reflexivity.
    + dump_pre_spatial.
      unfold problem_159_spec.
      left.
      split.
      * lia.
      * reflexivity.
Qed.

Lemma proof_of_p159_eat_return_wit_2 : p159_eat_return_wit_2.
Proof.
  pre_process.
  Exists ((number_pre + remaining_pre) :: 0 :: nil).
  Exists 2.
  Exists retval_2.
  sep_apply (IntArray.seg_single retval_2 0 (number_pre + remaining_pre)).
  sep_apply (IntArray.seg_single retval_2 1 0).
  replace (0 + 1) with 1 by lia.
  replace (1 + 1) with 2 by lia.
  rewrite (logic_equiv_sepcon_comm (IntArray.seg retval_2 1 2 (0 :: nil))).
  rewrite <- (logic_equiv_sepcon_assoc _ _ _).
  sep_apply (IntArray.seg_merge_to_seg retval_2 0 1 2
    ((number_pre + remaining_pre) :: nil) (0 :: nil)).
  2: { lia. }
  sep_apply (IntArray.seg_to_full retval_2 0 2
    ((number_pre + remaining_pre) :: 0 :: nil)).
  replace (retval_2 + 0 * sizeof(INT)) with retval_2 by lia.
  replace (2 - 0) with 2 by lia.
  split_pure_spatial.
  - cancel (&((retval) # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&((retval) # "<anonymous struct>" ->ₛ "size") # Int |-> 2).
    cancel (IntArray.full retval_2 2
      ((number_pre + remaining_pre) :: 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      compute. reflexivity.
    + dump_pre_spatial.
      unfold problem_159_spec.
      right.
      split.
      * lia.
      * reflexivity.
Qed.