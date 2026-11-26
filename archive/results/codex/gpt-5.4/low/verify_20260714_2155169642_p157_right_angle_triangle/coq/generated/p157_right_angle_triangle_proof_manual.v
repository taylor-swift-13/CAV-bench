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
From SimpleC.EE.CAV.verify_20260714_2155169642_p157_right_angle_triangle Require Import p157_right_angle_triangle_goal.
From SimpleC.EE.CAV.verify_20260714_2155169642_p157_right_angle_triangle Require Import p157_right_angle_triangle_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p157_right_angle_triangle.
Local Open Scope sac.

Lemma proof_of_right_angle_triangle_return_wit_1_split_goal_1 : right_angle_triangle_return_wit_1_split_goal_1.
Proof.
  unfold right_angle_triangle_return_wit_1_split_goal_1.
  unfold problem_157_spec_z, right_triangle_z.
  intros.
  right.
  split; [reflexivity|].
  intros [H | [H | H]]; tauto.
Qed.

Lemma proof_of_right_angle_triangle_return_wit_1 : right_angle_triangle_return_wit_1.
Proof.
  unfold right_angle_triangle_return_wit_1.
  left.
  intros.
  entailer!.
  apply proof_of_right_angle_triangle_return_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_right_angle_triangle_return_wit_2_split_goal_1 : right_angle_triangle_return_wit_2_split_goal_1.
Proof.
  unfold right_angle_triangle_return_wit_2_split_goal_1.
  unfold problem_157_spec_z, right_triangle_z.
  intros.
  left.
  split; [reflexivity|].
  now right; left.
Qed.

Lemma proof_of_right_angle_triangle_return_wit_2 : right_angle_triangle_return_wit_2.
Proof.
  unfold right_angle_triangle_return_wit_2.
  left.
  intros.
  entailer!.
  apply proof_of_right_angle_triangle_return_wit_2_split_goal_1; auto.
Qed.

Lemma proof_of_right_angle_triangle_return_wit_3_split_goal_1 : right_angle_triangle_return_wit_3_split_goal_1.
Proof.
  unfold right_angle_triangle_return_wit_3_split_goal_1.
  unfold problem_157_spec_z, right_triangle_z.
  intros.
  left.
  split; [reflexivity|].
  now left.
Qed.

Lemma proof_of_right_angle_triangle_return_wit_3 : right_angle_triangle_return_wit_3.
Proof.
  unfold right_angle_triangle_return_wit_3.
  left.
  intros.
  entailer!.
  apply proof_of_right_angle_triangle_return_wit_3_split_goal_1; auto.
Qed.

Lemma proof_of_right_angle_triangle_return_wit_4_split_goal_1 : right_angle_triangle_return_wit_4_split_goal_1.
Proof.
  unfold right_angle_triangle_return_wit_4_split_goal_1.
  unfold problem_157_spec_z, right_triangle_z.
  intros.
  left.
  split; [reflexivity|].
  now right; right.
Qed.

Lemma proof_of_right_angle_triangle_return_wit_4 : right_angle_triangle_return_wit_4.
Proof.
  unfold right_angle_triangle_return_wit_4.
  left.
  intros.
  entailer!.
  apply proof_of_right_angle_triangle_return_wit_4_split_goal_1; auto.
Qed.
