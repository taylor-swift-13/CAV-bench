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
From SimpleC.EE.CAV.verify_20260804_03254128888_p097_multiply Require Import p097_multiply_goal.
From SimpleC.EE.CAV.verify_20260804_03254128888_p097_multiply Require Import p097_multiply_proof_auto.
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
  unfold abs_return_wit_1_split_goal_1.
  intros.
  rewrite Z.abs_eq.
  - reflexivity.
  - auto with zarith.
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  unfold abs_return_wit_1.
  pre_process.
  rewrite Z.abs_eq; auto with zarith.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  unfold abs_return_wit_2_split_goal_1.
  intros.
  rewrite Z.abs_neq.
  - reflexivity.
  - auto with zarith.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  unfold abs_return_wit_2.
  pre_process.
  rewrite Z.abs_neq; auto with zarith.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_1 : multiply_safety_wit_1_split_goal_1.
Proof.
  unfold multiply_safety_wit_1_split_goal_1.
  pre_process.
  subst retval retval_2.
  assert (Hmod1 := Z.mod_pos_bound (Z.abs a_pre) 10 ltac:(lia)).
  assert (Hmod2 := Z.mod_pos_bound (Z.abs b_pre) 10 ltac:(lia)).
  nia.
Qed.

Lemma proof_of_multiply_safety_wit_1_split_goal_2 : multiply_safety_wit_1_split_goal_2.
Proof.
  unfold multiply_safety_wit_1_split_goal_2.
  pre_process.
  subst retval retval_2.
  assert (Hmod1 := Z.mod_pos_bound (Z.abs a_pre) 10 ltac:(lia)).
  assert (Hmod2 := Z.mod_pos_bound (Z.abs b_pre) 10 ltac:(lia)).
  nia.
Qed.

Lemma proof_of_multiply_safety_wit_1 : multiply_safety_wit_1.
Proof.
  unfold multiply_safety_wit_1.
  pre_process.
  split_pures.
  - subst retval retval_2.
    assert (Hmod1 := Z.mod_pos_bound (Z.abs a_pre) 10 ltac:(lia)).
    assert (Hmod2 := Z.mod_pos_bound (Z.abs b_pre) 10 ltac:(lia)).
    nia.
  - subst retval retval_2.
    assert (Hmod1 := Z.mod_pos_bound (Z.abs a_pre) 10 ltac:(lia)).
    assert (Hmod2 := Z.mod_pos_bound (Z.abs b_pre) 10 ltac:(lia)).
    nia.
Qed.

Lemma proof_of_multiply_return_wit_1_split_goal_1 : multiply_return_wit_1_split_goal_1.
Proof.
  unfold multiply_return_wit_1_split_goal_1.
  intros.
  unfold problem_97_spec.
  rewrite PreH2, PreH1.
  reflexivity.
Qed.

Lemma proof_of_multiply_return_wit_1 : multiply_return_wit_1.
Proof.
  unfold multiply_return_wit_1.
  pre_process.
  unfold problem_97_spec.
  rewrite PreH2, PreH1.
  reflexivity.
Qed.