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
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique Require Import p034_unique_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  exact SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique.p034_unique_goal.proof_of_contains_entail_wit_1.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  exact SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique.p034_unique_goal.proof_of_contains_entail_wit_2.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  exact SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique.p034_unique_goal.proof_of_contains_return_wit_1.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  exact SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique.p034_unique_goal.proof_of_contains_return_wit_2.
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  exact SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique.p034_unique_goal.proof_of_p034_unique_entail_wit_1.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  exact SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique.p034_unique_goal.proof_of_p034_unique_entail_wit_2_1.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  exact SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique.p034_unique_goal.proof_of_p034_unique_entail_wit_2_2.
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  exact SimpleC.EE.CAV.verify_20260617_2203524538_p034_unique.p034_unique_goal.proof_of_p034_unique_return_wit_1.
Qed.
