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
From SimpleC.EE.CAV.verify_20260720_04153423610_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260720_04153423610_p097_multiply Require Import p097_multiply_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p097_multiply.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_1 : multiply_safety_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_multiply_safety_wit_1_split_goal_2 : multiply_safety_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  pre_process.
  pose proof Z.abs_nonneg a_pre as Ha.
  pose proof Z.abs_nonneg b_pre as Hb.
  assert (Hrv1 : 0 <= retval) by lia.
  assert (Hrv2 : 0 <= retval_2) by lia.
  pose proof Z.rem_bound_pos_pos retval 10 ltac:(lia) Hrv1 as Hr1.
  pose proof Z.rem_bound_pos_pos retval_2 10 ltac:(lia) Hrv2 as Hr2.
  entailer!.
Qed.

Lemma proof_of_multiply_return_wit_1_split_goal_1 : multiply_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_97_spec.
  try subst retval; try subst retval_2.
  rewrite (Z.rem_mod_nonneg (Z.abs a_pre) 10 (Z.abs_nonneg a_pre) ltac:(lia)).
  rewrite (Z.rem_mod_nonneg (Z.abs b_pre) 10 (Z.abs_nonneg b_pre) ltac:(lia)).
  reflexivity.
Qed.

