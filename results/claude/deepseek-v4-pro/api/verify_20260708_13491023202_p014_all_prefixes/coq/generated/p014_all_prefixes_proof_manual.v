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
From SimpleC.EE.CAV.verify_20260708_13491023202_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260708_13491023202_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.
Local Open Scope sac.

Lemma proof_of_all_prefixes_safety_wit_3_split_goal_1 : all_prefixes_safety_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_safety_wit_3_split_goal_2 : all_prefixes_safety_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_all_prefixes_safety_wit_3 : all_prefixes_safety_wit_3.
Proof. Admitted. 

Lemma proof_of_all_prefixes_safety_wit_7_split_goal_1 : all_prefixes_safety_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_safety_wit_7_split_goal_2 : all_prefixes_safety_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_all_prefixes_safety_wit_7 : all_prefixes_safety_wit_7.
Proof. Admitted. 

Lemma proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_all_prefixes_entail_wit_2_split_goal_emp : all_prefixes_entail_wit_2_split_goal_emp.
Proof. Abort.

Lemma proof_of_all_prefixes_entail_wit_2 : all_prefixes_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_all_prefixes_entail_wit_4 : all_prefixes_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof. Admitted. 

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof. Admitted. 

Lemma proof_of_all_prefixes_partial_solve_wit_4_pure_split_goal_1 : all_prefixes_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_4_pure : all_prefixes_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_all_prefixes_partial_solve_wit_5_pure_split_goal_1 : all_prefixes_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_5_pure_split_goal_2 : all_prefixes_partial_solve_wit_5_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_5_pure_split_goal_3 : all_prefixes_partial_solve_wit_5_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_5_pure : all_prefixes_partial_solve_wit_5_pure.
Proof. Admitted. 

