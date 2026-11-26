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
From SimpleC.EE.CAV.verify_20260706_16491610995_p113_odd_count Require Import p113_odd_count_goal.
From SimpleC.EE.CAV.verify_20260706_16491610995_p113_odd_count Require Import p113_odd_count_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p113_odd_count.
Local Open Scope sac.

Lemma proof_of_odd_count_safety_wit_37_split_goal_1 : odd_count_safety_wit_37_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_safety_wit_37_split_goal_2 : odd_count_safety_wit_37_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_safety_wit_37 : proof_of_odd_count_safety_wit_37.
Proof. Left. exact proof_of_odd_count_safety_wit_37_split_goal_1. Qed.

Lemma proof_of_odd_count_safety_wit_38_split_goal_1 : odd_count_safety_wit_38_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_safety_wit_38_split_goal_2 : odd_count_safety_wit_38_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_safety_wit_38 : proof_of_odd_count_safety_wit_38.
Proof. Left. exact proof_of_odd_count_safety_wit_38_split_goal_1. Qed.

Lemma proof_of_odd_count_safety_wit_40_split_goal_1 : odd_count_safety_wit_40_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_safety_wit_40_split_goal_2 : odd_count_safety_wit_40_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_safety_wit_40 : proof_of_odd_count_safety_wit_40.
Proof. Left. exact proof_of_odd_count_safety_wit_40_split_goal_1. Qed.

Lemma proof_of_odd_count_safety_wit_42_split_goal_1 : odd_count_safety_wit_42_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_safety_wit_42_split_goal_2 : odd_count_safety_wit_42_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_safety_wit_42 : proof_of_odd_count_safety_wit_42.
Proof. Left. exact proof_of_odd_count_safety_wit_42_split_goal_1. Qed.

Lemma proof_of_odd_count_entail_wit_1 : odd_count_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_2 : odd_count_entail_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_3 : odd_count_entail_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_4_1 : odd_count_entail_wit_4_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_4_2 : odd_count_entail_wit_4_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_4_3 : odd_count_entail_wit_4_3.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_4_4 : odd_count_entail_wit_4_4.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_5 : odd_count_entail_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_6 : odd_count_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_7 : odd_count_entail_wit_7.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_8 : odd_count_entail_wit_8.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_9 : odd_count_entail_wit_9.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_10 : odd_count_entail_wit_10.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_11_1 : odd_count_entail_wit_11_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_11_2 : odd_count_entail_wit_11_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_12 : odd_count_entail_wit_12.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_13 : odd_count_entail_wit_13.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_entail_wit_14 : odd_count_entail_wit_14.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_return_wit_1 : odd_count_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_partial_solve_wit_6_pure_split_goal_1 : odd_count_partial_solve_wit_6_pure_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_partial_solve_wit_6_pure_split_goal_2 : odd_count_partial_solve_wit_6_pure_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_odd_count_partial_solve_wit_6_pure : odd_count_partial_solve_wit_6_pure.
Proof. Left. exact proof_of_odd_count_partial_solve_wit_6_pure_split_goal_1. Qed.

