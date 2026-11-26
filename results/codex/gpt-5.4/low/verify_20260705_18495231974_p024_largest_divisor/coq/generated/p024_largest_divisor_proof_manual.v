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
From SimpleC.EE.CAV.verify_20260705_18495231974_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260705_18495231974_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import coins_24.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_1 : largest_divisor_safety_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_2 : largest_divisor_safety_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof. Admitted. 

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_1 : largest_divisor_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_2 : largest_divisor_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_largest_divisor_return_wit_1_split_goal_1 : largest_divisor_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof. Admitted. 

Lemma proof_of_largest_divisor_return_wit_2_split_goal_1 : largest_divisor_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof. Admitted. 

