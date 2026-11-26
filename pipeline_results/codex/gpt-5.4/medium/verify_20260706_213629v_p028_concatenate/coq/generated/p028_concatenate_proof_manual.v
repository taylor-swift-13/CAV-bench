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
From SimpleC.EE.CAV.verify_20260706_213629v_p028_concatenate Require Import p028_concatenate_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p028_concatenate_safety_wit_4 : p028_concatenate_safety_wit_4.
Proof.
  left; intros.
  split_pures; entailer!; lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_1 : p028_concatenate_entail_wit_1.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_2 : p028_concatenate_entail_wit_2.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_3 : p028_concatenate_entail_wit_3.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_4 : p028_concatenate_entail_wit_4.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_5 : p028_concatenate_entail_wit_5.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_6 : p028_concatenate_entail_wit_6.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_7 : p028_concatenate_entail_wit_7.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_8 : p028_concatenate_entail_wit_8.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_9 : p028_concatenate_entail_wit_9.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_10 : p028_concatenate_entail_wit_10.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_11 : p028_concatenate_entail_wit_11.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_entail_wit_12 : p028_concatenate_entail_wit_12.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_return_wit_1 : p028_concatenate_return_wit_1.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.

Lemma proof_of_p028_concatenate_partial_solve_wit_2_pure : p028_concatenate_partial_solve_wit_2_pure.
Proof.
  pre_process_default; try entailer!; try lia.
Qed.
