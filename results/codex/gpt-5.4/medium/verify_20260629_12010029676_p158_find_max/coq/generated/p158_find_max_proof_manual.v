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
From SimpleC.EE.CAV.verify_20260629_12010029676_p158_find_max Require Import p158_find_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p158_find_max.
Local Open Scope sac.

Lemma proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Proof.
  pre_process_default; try entailer!; simpl; auto.
Qed.

Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_9 : find_max_entail_wit_9.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_10_1 : find_max_entail_wit_10_1.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_10_2 : find_max_entail_wit_10_2.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_13_1 : find_max_entail_wit_13_1.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_13_2 : find_max_entail_wit_13_2.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_13_3 : find_max_entail_wit_13_3.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_13_4 : find_max_entail_wit_13_4.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_13_5 : find_max_entail_wit_13_5.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_14 : find_max_entail_wit_14.
Proof.
  pre_process_default; try entailer!; simpl; try lia; auto.
Qed.
