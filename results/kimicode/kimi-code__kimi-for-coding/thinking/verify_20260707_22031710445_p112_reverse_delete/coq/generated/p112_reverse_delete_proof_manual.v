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
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From SimpleC.EE.CAV.verify_20260707_22031710445_p112_reverse_delete Require Import p112_reverse_delete_goal.
From SimpleC.EE.CAV.verify_20260707_22031710445_p112_reverse_delete Require Import p112_reverse_delete_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p112_reverse_delete.
Local Open Scope sac.

Local Ltac destruct_conjs :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Local Ltac solve_safety_core :=
  pre_process; Intros;
  try (match goal with
       | H : filter_prefix_state_112 ?s ?c ?i ?out |- _ =>
           pose proof (filter_prefix_state_112_length_le s c i out H) as Hlen
       end);
  unfold filter_prefix_state_112, palindrome_scan_state_112, string_length in *;
  simpl in *;
  destruct_conjs.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_1 : reverse_delete_safety_wit_20_split_goal_1.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_2 : reverse_delete_safety_wit_20_split_goal_2.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_20 : reverse_delete_safety_wit_20.
Proof. left. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_1 : reverse_delete_safety_wit_21_split_goal_1.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_2 : reverse_delete_safety_wit_21_split_goal_2.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_21 : reverse_delete_safety_wit_21.
Proof. left. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_1 : reverse_delete_safety_wit_22_split_goal_1.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_2 : reverse_delete_safety_wit_22_split_goal_2.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_22 : reverse_delete_safety_wit_22.
Proof. left. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_1 : reverse_delete_safety_wit_23_split_goal_1.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_2 : reverse_delete_safety_wit_23_split_goal_2.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_23 : reverse_delete_safety_wit_23.
Proof. left. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_1 : reverse_delete_safety_wit_28_split_goal_1.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_2 : reverse_delete_safety_wit_28_split_goal_2.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_28 : reverse_delete_safety_wit_28.
Proof. left. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_1 : reverse_delete_safety_wit_29_split_goal_1.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_2 : reverse_delete_safety_wit_29_split_goal_2.
Proof. solve_safety_core. entailer!. Qed.

Lemma proof_of_reverse_delete_safety_wit_29 : reverse_delete_safety_wit_29.
Proof. left. solve_safety_core. entailer!. Qed.
(* test *)
