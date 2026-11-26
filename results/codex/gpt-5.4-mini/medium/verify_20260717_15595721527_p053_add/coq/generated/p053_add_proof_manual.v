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
From SimpleC.EE.CAV.verify_20260717_15595721527_p053_add Require Import p053_add_goal.
From SimpleC.EE.CAV.verify_20260717_15595721527_p053_add Require Import p053_add_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p053_add.
Local Open Scope sac.

Lemma proof_of_add_return_wit_1_split_goal_1 : add_return_wit_1_split_goal_1.
Proof.
  intros y_pre x_pre PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  unfold problem_53_spec.
  reflexivity.
Qed.

Lemma proof_of_add_return_wit_1 : add_return_wit_1.
Proof.
  left.
  intros y_pre x_pre PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  unfold problem_53_spec.
  entailer!.
Qed.
