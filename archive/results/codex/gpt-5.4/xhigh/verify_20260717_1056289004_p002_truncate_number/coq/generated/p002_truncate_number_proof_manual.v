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
From SimpleC.EE.CAV.verify_20260717_1056289004_p002_truncate_number Require Import p002_truncate_number_goal.
From SimpleC.EE.CAV.verify_20260717_1056289004_p002_truncate_number Require Import p002_truncate_number_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p002_truncate_number.
Local Open Scope sac.

Lemma proof_of_truncate_number_return_wit_1_split_goal_1 : truncate_number_return_wit_1_split_goal_1.
Proof.
  pre_process.
  rewrite Z.rem_mod_nonneg by lia.
  unfold problem_2_spec_z.
  split.
  - reflexivity.
  - apply Z.mod_pos_bound.
    lia.
Qed.

Lemma proof_of_truncate_number_return_wit_1 : truncate_number_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  apply proof_of_truncate_number_return_wit_1_split_goal_1; auto.
Qed.
