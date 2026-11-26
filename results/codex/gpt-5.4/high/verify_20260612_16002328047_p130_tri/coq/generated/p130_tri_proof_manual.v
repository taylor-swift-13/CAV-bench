Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260612_16002328047_p130_tri Require Import p130_tri_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p130_tri.
Local Open Scope sac.

Lemma proof_of_p130_tri_safety_wit_14 : p130_tri_safety_wit_14.
Proof.
  exact proof_of_p130_tri_safety_wit_14.
Qed.

Lemma proof_of_p130_tri_entail_wit_1 : p130_tri_entail_wit_1.
Proof.
  exact proof_of_p130_tri_entail_wit_1.
Qed.

Lemma proof_of_p130_tri_entail_wit_2_1 : p130_tri_entail_wit_2_1.
Proof.
  exact proof_of_p130_tri_entail_wit_2_1.
Qed.

Lemma proof_of_p130_tri_entail_wit_2_2 : p130_tri_entail_wit_2_2.
Proof.
  exact proof_of_p130_tri_entail_wit_2_2.
Qed.

Lemma proof_of_p130_tri_return_wit_1 : p130_tri_return_wit_1.
Proof.
  exact proof_of_p130_tri_return_wit_1.
Qed.

Lemma proof_of_p130_tri_return_wit_2 : p130_tri_return_wit_2.
Proof.
  exact proof_of_p130_tri_return_wit_2.
Qed.
