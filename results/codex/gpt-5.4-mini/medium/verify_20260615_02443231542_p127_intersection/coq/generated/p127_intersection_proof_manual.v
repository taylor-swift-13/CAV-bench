Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_02443231542_p127_intersection Require Import p127_intersection_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p127_intersection.
Local Open Scope sac.

Module ManualExports.
  Module GoalVC.
  Include p127_intersection_goal.VC_Correct.
  End GoalVC.

  Definition proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5 :=
    GoalVC.proof_of_p127_intersection_safety_wit_5.
  Definition proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6 :=
    GoalVC.proof_of_p127_intersection_safety_wit_6.
  Definition proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7 :=
    GoalVC.proof_of_p127_intersection_safety_wit_7.
  Definition proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8 :=
    GoalVC.proof_of_p127_intersection_safety_wit_8.
  Definition proof_of_p127_intersection_safety_wit_21 : p127_intersection_safety_wit_21 :=
    GoalVC.proof_of_p127_intersection_safety_wit_21.
  Definition proof_of_p127_intersection_safety_wit_22 : p127_intersection_safety_wit_22 :=
    GoalVC.proof_of_p127_intersection_safety_wit_22.
  Definition proof_of_p127_intersection_safety_wit_23 : p127_intersection_safety_wit_23 :=
    GoalVC.proof_of_p127_intersection_safety_wit_23.
  Definition proof_of_p127_intersection_safety_wit_24 : p127_intersection_safety_wit_24 :=
    GoalVC.proof_of_p127_intersection_safety_wit_24.
  Definition proof_of_p127_intersection_safety_wit_41 : p127_intersection_safety_wit_41 :=
    GoalVC.proof_of_p127_intersection_safety_wit_41.
  Definition proof_of_p127_intersection_safety_wit_42 : p127_intersection_safety_wit_42 :=
    GoalVC.proof_of_p127_intersection_safety_wit_42.
  Definition proof_of_p127_intersection_safety_wit_43 : p127_intersection_safety_wit_43 :=
    GoalVC.proof_of_p127_intersection_safety_wit_43.
  Definition proof_of_p127_intersection_safety_wit_44 : p127_intersection_safety_wit_44 :=
    GoalVC.proof_of_p127_intersection_safety_wit_44.

  Definition proof_of_p127_intersection_entail_wit_1_1 : p127_intersection_entail_wit_1_1 :=
    GoalVC.proof_of_p127_intersection_entail_wit_1_1.
  Definition proof_of_p127_intersection_entail_wit_1_2 : p127_intersection_entail_wit_1_2 :=
    GoalVC.proof_of_p127_intersection_entail_wit_1_2.
  Definition proof_of_p127_intersection_entail_wit_1_3 : p127_intersection_entail_wit_1_3 :=
    GoalVC.proof_of_p127_intersection_entail_wit_1_3.
  Definition proof_of_p127_intersection_entail_wit_1_4 : p127_intersection_entail_wit_1_4 :=
    GoalVC.proof_of_p127_intersection_entail_wit_1_4.
  Definition proof_of_p127_intersection_entail_wit_2_1 : p127_intersection_entail_wit_2_1 :=
    GoalVC.proof_of_p127_intersection_entail_wit_2_1.
  Definition proof_of_p127_intersection_entail_wit_2_2 : p127_intersection_entail_wit_2_2 :=
    GoalVC.proof_of_p127_intersection_entail_wit_2_2.
  Definition proof_of_p127_intersection_entail_wit_2_3 : p127_intersection_entail_wit_2_3 :=
    GoalVC.proof_of_p127_intersection_entail_wit_2_3.
  Definition proof_of_p127_intersection_entail_wit_2_4 : p127_intersection_entail_wit_2_4 :=
    GoalVC.proof_of_p127_intersection_entail_wit_2_4.
  Definition proof_of_p127_intersection_entail_wit_3_1 : p127_intersection_entail_wit_3_1 :=
    GoalVC.proof_of_p127_intersection_entail_wit_3_1.
  Definition proof_of_p127_intersection_entail_wit_3_2 : p127_intersection_entail_wit_3_2 :=
    GoalVC.proof_of_p127_intersection_entail_wit_3_2.
  Definition proof_of_p127_intersection_entail_wit_3_3 : p127_intersection_entail_wit_3_3 :=
    GoalVC.proof_of_p127_intersection_entail_wit_3_3.
  Definition proof_of_p127_intersection_entail_wit_3_4 : p127_intersection_entail_wit_3_4 :=
    GoalVC.proof_of_p127_intersection_entail_wit_3_4.

  Definition proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1 :=
    GoalVC.proof_of_p127_intersection_return_wit_1.
  Definition proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2 :=
    GoalVC.proof_of_p127_intersection_return_wit_2.
  Definition proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3 :=
    GoalVC.proof_of_p127_intersection_return_wit_3.
  Definition proof_of_p127_intersection_return_wit_4 : p127_intersection_return_wit_4 :=
    GoalVC.proof_of_p127_intersection_return_wit_4.
  Definition proof_of_p127_intersection_return_wit_5 : p127_intersection_return_wit_5 :=
    GoalVC.proof_of_p127_intersection_return_wit_5.
  Definition proof_of_p127_intersection_return_wit_6 : p127_intersection_return_wit_6 :=
    GoalVC.proof_of_p127_intersection_return_wit_6.
  Definition proof_of_p127_intersection_return_wit_7 : p127_intersection_return_wit_7 :=
    GoalVC.proof_of_p127_intersection_return_wit_7.
  Definition proof_of_p127_intersection_return_wit_8 : p127_intersection_return_wit_8 :=
    GoalVC.proof_of_p127_intersection_return_wit_8.
End ManualExports.

Export ManualExports.
