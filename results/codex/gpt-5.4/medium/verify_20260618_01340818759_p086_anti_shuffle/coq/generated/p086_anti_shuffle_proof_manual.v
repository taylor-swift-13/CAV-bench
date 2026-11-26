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
From SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle Require Import p086_anti_shuffle_goal p086_anti_shuffle_manual_axioms.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p086_anti_shuffle.
Local Open Scope sac.

Lemma proof_of_p086_anti_shuffle_entail_wit_1 : p086_anti_shuffle_entail_wit_1.
Proof.
  exact SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle.p086_anti_shuffle_manual_axioms.proof_of_p086_anti_shuffle_entail_wit_1.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Proof.
  exact SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle.p086_anti_shuffle_manual_axioms.proof_of_p086_anti_shuffle_entail_wit_2_1.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Proof.
  exact SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle.p086_anti_shuffle_manual_axioms.proof_of_p086_anti_shuffle_entail_wit_2_2.
Qed.

Lemma proof_of_p086_anti_shuffle_return_wit_1 : p086_anti_shuffle_return_wit_1.
Proof.
  exact SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle.p086_anti_shuffle_manual_axioms.proof_of_p086_anti_shuffle_return_wit_1.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_8_pure : p086_anti_shuffle_partial_solve_wit_8_pure.
Proof.
  exact SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle.p086_anti_shuffle_manual_axioms.proof_of_p086_anti_shuffle_partial_solve_wit_8_pure.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_10_pure : p086_anti_shuffle_partial_solve_wit_10_pure.
Proof.
  exact SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle.p086_anti_shuffle_manual_axioms.proof_of_p086_anti_shuffle_partial_solve_wit_10_pure.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_11_pure : p086_anti_shuffle_partial_solve_wit_11_pure.
Proof.
  exact SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle.p086_anti_shuffle_manual_axioms.proof_of_p086_anti_shuffle_partial_solve_wit_11_pure.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_12_pure : p086_anti_shuffle_partial_solve_wit_12_pure.
Proof.
  exact SimpleC.EE.CAV.verify_20260618_01340818759_p086_anti_shuffle.p086_anti_shuffle_manual_axioms.proof_of_p086_anti_shuffle_partial_solve_wit_12_pure.
Qed.
