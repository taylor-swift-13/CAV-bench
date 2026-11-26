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
From SimpleC.EE.CAV.verify_20260717_14295426393_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260717_14295426393_p097_multiply Require Import p097_multiply_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p097_multiply.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_1 : multiply_safety_wit_1_split_goal_1.
Proof.
  pre_process.
  subst.
  change INT_MAX with 2147483647.
  pose proof Z.rem_bound_pos_pos (Zabs a_pre) 10.
  pose proof Z.rem_bound_pos_pos (Zabs b_pre) 10.
  entailer!.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_2 : multiply_safety_wit_1_split_goal_2.
Proof.
  pre_process.
  subst.
  change INT_MIN with (-2147483648).
  pose proof Z.rem_bound_pos_pos (Zabs a_pre) 10.
  pose proof Z.rem_bound_pos_pos (Zabs b_pre) 10.
  entailer!.
Qed.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  left.
  pre_process.
  split_pures.
  - exact (proof_of_multiply_safety_wit_1_split_goal_1
      b_pre a_pre retval retval_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
  - exact (proof_of_multiply_safety_wit_1_split_goal_2
      b_pre a_pre retval retval_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_multiply_return_wit_1_split_goal_1 : multiply_return_wit_1_split_goal_1.
Proof.
  pre_process.
  subst.
  unfold problem_97_spec.
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  reflexivity.
Qed.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  aggressive_pre_process.
  exact (proof_of_multiply_return_wit_1_split_goal_1
    b_pre a_pre retval retval_2
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.
