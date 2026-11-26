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
From SimpleC.EE.CAV.verify_20260616_11535724669_p069_search Require Import p069_search_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p069_search.
Local Open Scope sac.

Lemma proof_of_p069_search_safety_wit_14 : p069_search_safety_wit_14.
Proof.
  pre_process.
  Show.
Abort.

Lemma proof_of_p069_search_entail_wit_1 : p069_search_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_2 : p069_search_entail_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_3 : p069_search_entail_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_4_1 : p069_search_entail_wit_4_1.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_4_2 : p069_search_entail_wit_4_2.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_4_3 : p069_search_entail_wit_4_3.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_4_4 : p069_search_entail_wit_4_4.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_5 : p069_search_entail_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_6 : p069_search_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_7_1 : p069_search_entail_wit_7_1.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_7_2 : p069_search_entail_wit_7_2.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_7_3 : p069_search_entail_wit_7_3.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_entail_wit_7_4 : p069_search_entail_wit_7_4.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_return_wit_1 : p069_search_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_partial_solve_wit_13_pure : p069_search_partial_solve_wit_13_pure.
Proof. pre_process. Qed.

Lemma proof_of_p069_search_partial_solve_wit_14_pure : p069_search_partial_solve_wit_14_pure.
Proof. pre_process. Qed.
