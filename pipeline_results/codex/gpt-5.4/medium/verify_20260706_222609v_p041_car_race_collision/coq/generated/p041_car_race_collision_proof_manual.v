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
From SimpleC.EE.CAV.verify_20260706_222609v_p041_car_race_collision Require Import p041_car_race_collision_goal.
From SimpleC.EE.CAV.verify_20260706_222609v_p041_car_race_collision Require Import p041_car_race_collision_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p041_car_race_collision_safety_wit_1_split_goal_1 : p041_car_race_collision_safety_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p041_car_race_collision_safety_wit_1_split_goal_2 : p041_car_race_collision_safety_wit_1_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p041_car_race_collision_safety_wit_1 : p041_car_race_collision_safety_wit_1.
Proof.
  left.
  pre_process.
Qed.
