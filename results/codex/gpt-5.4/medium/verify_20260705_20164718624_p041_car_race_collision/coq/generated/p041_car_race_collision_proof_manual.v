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
From SimpleC.EE.CAV.verify_20260705_20164718624_p041_car_race_collision Require Import p041_car_race_collision_goal.
From SimpleC.EE.CAV.verify_20260705_20164718624_p041_car_race_collision Require Import p041_car_race_collision_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260705_20164718624_p041_car_race_collision.p041_car_race_collision_lib.
Local Open Scope sac.

Lemma proof_of_car_race_collision_safety_wit_1_split_goal_1 : car_race_collision_safety_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_car_race_collision_safety_wit_1_split_goal_2 : car_race_collision_safety_wit_1_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_car_race_collision_safety_wit_1 : car_race_collision_safety_wit_1.
Proof.
  left.
  intros.
  split.
  - apply proof_of_car_race_collision_safety_wit_1_split_goal_1; auto.
  - apply proof_of_car_race_collision_safety_wit_1_split_goal_2; auto.
Qed.

Lemma proof_of_car_race_collision_return_wit_1_split_goal_1 : car_race_collision_return_wit_1_split_goal_1.
Proof.
  intros n_pre PreH1 PreH2 m Hm.
  unfold coq_prop.
  unfold problem_41_spec_z.
  split.
  - exact PreH1.
  - reflexivity.
Qed.

Lemma proof_of_car_race_collision_return_wit_1 : car_race_collision_return_wit_1.
Proof.
  left.
  intros n_pre PreH1 PreH2 m Hm.
  split.
  - apply proof_of_car_race_collision_return_wit_1_split_goal_1; auto.
  - exact (proj2 Hm).
Qed.
