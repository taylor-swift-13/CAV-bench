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
From SimpleC.EE.CAV.verify_20260721_05171918315_p159_eat Require Import p159_eat_goal.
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
  intros remaining_pre need_pre number_pre retval retval_2.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hgt. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
    unfold problem_159_pre in Hpre.
    destruct Hpre as [Hn [Hnd Hrm]].
    entailer!.
  - Intros_p Hgt. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
    unfold problem_159_pre in Hpre.
    destruct Hpre as [Hn [Hnd Hrm]].
    dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p159_eat_safety_wit_10 : p159_eat_safety_wit_10.
Proof.
  intros remaining_pre need_pre number_pre retval retval_2.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
    unfold problem_159_pre in Hpre.
    destruct Hpre as [Hn [Hnd Hrm]].
    entailer!.
  - Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
    unfold problem_159_pre in Hpre.
    destruct Hpre as [Hn [Hnd Hrm]].
    dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p159_eat_safety_wit_12 : p159_eat_safety_wit_12.
Proof.
  intros remaining_pre need_pre number_pre retval retval_2.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
    unfold problem_159_pre in Hpre.
    destruct Hpre as [Hn [Hnd Hrm]].
    entailer!.
  - Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
    unfold problem_159_pre in Hpre.
    destruct Hpre as [Hn [Hnd Hrm]].
    dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p159_eat_return_wit_1 : p159_eat_return_wit_1.
Proof.
  intros remaining_pre need_pre number_pre retval retval_2.
  Exists ((number_pre + need_pre) :: (remaining_pre - need_pre) :: nil).
  Exists 2.
  Exists retval_2.
  split_pure_spatial.
  - unfold IntArray.full, store_array, store_array_rec. simpl. entailer!.
  - split_pures.
    + Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      dump_pre_spatial.
      exact Hret.
    + Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      dump_pre_spatial.
      exact Hnz1.
    + Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      dump_pre_spatial.
      reflexivity.
    + Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      dump_pre_spatial.
      simpl.
      reflexivity.
    + Intros_p Hle. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      unfold problem_159_pre in Hpre.
      destruct Hpre as [Hn [Hnd Hrm]].
      dump_pre_spatial.
      unfold problem_159_spec.
      left.
      split.
      * lia.
      * reflexivity.
Qed.

Lemma proof_of_p159_eat_return_wit_2 : p159_eat_return_wit_2.
Proof.
  intros remaining_pre need_pre number_pre retval retval_2.
  Exists ((number_pre + remaining_pre) :: 0 :: nil).
  Exists 2.
  Exists retval_2.
  split_pure_spatial.
  - unfold IntArray.full, store_array, store_array_rec. simpl. entailer!.
  - split_pures.
    + Intros_p Hgt. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      dump_pre_spatial.
      exact Hret.
    + Intros_p Hgt. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      dump_pre_spatial.
      exact Hnz1.
    + Intros_p Hgt. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      dump_pre_spatial.
      reflexivity.
    + Intros_p Hgt. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      dump_pre_spatial.
      simpl.
      reflexivity.
    + Intros_p Hgt. Intros_p Hnz1. Intros_p Hnz2. Intros_p Hret. Intros_p Hpre.
      unfold problem_159_pre in Hpre.
      destruct Hpre as [Hn [Hnd Hrm]].
      dump_pre_spatial.
      unfold problem_159_spec.
      right.
      split.
      * lia.
      * reflexivity.
Qed.
