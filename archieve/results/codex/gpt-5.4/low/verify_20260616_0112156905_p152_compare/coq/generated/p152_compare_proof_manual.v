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
From SimpleC.EE.CAV.verify_20260616_0112156905_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

Definition goal_proof_of_abs_return_wit_1 := proof_of_abs_return_wit_1.
Definition goal_proof_of_abs_return_wit_2 := proof_of_abs_return_wit_2.
Definition goal_proof_of_p152_compare_safety_wit_5 := proof_of_p152_compare_safety_wit_5.
Definition goal_proof_of_p152_compare_entail_wit_1 := proof_of_p152_compare_entail_wit_1.
Definition goal_proof_of_p152_compare_entail_wit_2 := proof_of_p152_compare_entail_wit_2.
Definition goal_proof_of_p152_compare_return_wit_1 := proof_of_p152_compare_return_wit_1.
Definition goal_proof_of_p152_compare_partial_solve_wit_5_pure := proof_of_p152_compare_partial_solve_wit_5_pure.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  exact goal_proof_of_abs_return_wit_1.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  exact goal_proof_of_abs_return_wit_2.
Qed.

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
  exact goal_proof_of_p152_compare_safety_wit_5.
Qed.

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  exact goal_proof_of_p152_compare_entail_wit_1.
Qed.

Lemma proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Proof.
  exact goal_proof_of_p152_compare_entail_wit_2.
Qed.

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  exact goal_proof_of_p152_compare_return_wit_1.
Qed.

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
  exact goal_proof_of_p152_compare_partial_solve_wit_5_pure.
Qed.
