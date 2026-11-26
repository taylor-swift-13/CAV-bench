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
From SimpleC.EE.CAV.verify_20260622_19011312645_p159_eat Require Import p159_eat_goal.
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
  split_pures; dump_pre_spatial; unfold problem_159_pre in *; lia.
Qed.

Lemma proof_of_p159_eat_safety_wit_10 : p159_eat_safety_wit_10.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; unfold problem_159_pre in *; lia.
Qed.

Lemma proof_of_p159_eat_safety_wit_12 : p159_eat_safety_wit_12.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; unfold problem_159_pre in *; lia.
Qed.

Lemma proof_of_p159_eat_return_wit_1 : p159_eat_return_wit_1.
Proof.
  pre_process.
  Exists ((number_pre + need_pre) :: (remaining_pre - need_pre) :: nil) 2 retval_2.
  rewrite (IntArray.full_unfold retval_2 2 ((remaining_pre - need_pre) :: nil)
             (number_pre + need_pre)).
  rewrite (IntArray.seg_unfold retval_2 1 2 nil (remaining_pre - need_pre)).
  rewrite (IntArray.seg_empty retval_2 2 2).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (((retval_2 + (0 * sizeof ( INT))) ) # Int |-> (number_pre + need_pre)).
    cancel (((retval_2 + (1 * sizeof ( INT))) ) # Int |-> (remaining_pre - need_pre)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_cons, Zlength_nil. reflexivity.
    + dump_pre_spatial. unfold problem_159_spec. left. split; [lia | reflexivity].
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p159_eat_return_wit_2 : p159_eat_return_wit_2.
Proof.
  pre_process.
  Exists ((number_pre + remaining_pre) :: 0 :: nil) 2 retval_2.
  rewrite (IntArray.full_unfold retval_2 2 (0 :: nil)
             (number_pre + remaining_pre)).
  rewrite (IntArray.seg_unfold retval_2 1 2 nil 0).
  rewrite (IntArray.seg_empty retval_2 2 2).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (((retval_2 + (0 * sizeof ( INT))) ) # Int |-> (number_pre + remaining_pre)).
    cancel (((retval_2 + (1 * sizeof ( INT))) ) # Int |-> 0).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_cons, Zlength_nil. reflexivity.
    + dump_pre_spatial. unfold problem_159_spec. right. split; [lia | reflexivity].
    + dump_pre_spatial. reflexivity.
Qed.
