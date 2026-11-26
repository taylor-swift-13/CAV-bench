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
From SimpleC.EE.CAV.verify_20260617_21173619775_p015_string_sequence Require Import p015_string_sequence_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p015_string_sequence.
Require Import p015_string_sequence.
Require Import base_conversion_lib.
Local Open Scope sac.

Declare Module GoalWitnesses : VC_Correct.

Lemma proof_of_p015_string_sequence_safety_wit_19 : p015_string_sequence_safety_wit_19.
Proof.
  exact GoalWitnesses.proof_of_p015_string_sequence_safety_wit_19.
Qed.

Lemma proof_of_p015_string_sequence_safety_wit_34 : p015_string_sequence_safety_wit_34.
Proof.
  exact GoalWitnesses.proof_of_p015_string_sequence_safety_wit_34.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_1 : p015_string_sequence_entail_wit_1.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_1. Qed.

Lemma proof_of_p015_string_sequence_entail_wit_4 : p015_string_sequence_entail_wit_4.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_4. Qed.

Lemma proof_of_p015_string_sequence_entail_wit_5 : p015_string_sequence_entail_wit_5.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_5. Qed.

Lemma proof_of_p015_string_sequence_entail_wit_6 : p015_string_sequence_entail_wit_6.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_6. Qed.

Lemma proof_of_p015_string_sequence_entail_wit_7 : p015_string_sequence_entail_wit_7.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_7. Qed.

Lemma proof_of_p015_string_sequence_entail_wit_8 : p015_string_sequence_entail_wit_8.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_8. Qed.

Lemma proof_of_p015_string_sequence_entail_wit_11 : p015_string_sequence_entail_wit_11.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_11. Qed.

Lemma proof_of_p015_string_sequence_entail_wit_12 : p015_string_sequence_entail_wit_12.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_12. Qed.

Lemma proof_of_p015_string_sequence_entail_wit_13 : p015_string_sequence_entail_wit_13.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_entail_wit_13. Qed.

Lemma proof_of_p015_string_sequence_return_wit_1 : p015_string_sequence_return_wit_1.
Proof. exact GoalWitnesses.proof_of_p015_string_sequence_return_wit_1. Qed.
