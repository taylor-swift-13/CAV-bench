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
From SimpleC.EE.CAV.verify_20260708_04311629229_p158_find_max Require Import p158_find_max_goal.
From SimpleC.EE.CAV.verify_20260708_04311629229_p158_find_max Require Import p158_find_max_proof_auto.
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
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_6_split_goal_1 : find_max_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_6_split_goal_2 : find_max_entail_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_6_split_goal_3 : find_max_entail_wit_6_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_6_split_goal_spatial : find_max_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_7_split_goal_1 : find_max_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_7_split_goal_2 : find_max_entail_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_7_split_goal_3 : find_max_entail_wit_7_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_7_split_goal_4 : find_max_entail_wit_7_split_goal_4.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_8_split_goal_1 : find_max_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8_split_goal_2 : find_max_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8_split_goal_spatial : find_max_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_9_1_split_goal_1 : find_max_entail_wit_9_1_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_1_split_goal_2 : find_max_entail_wit_9_1_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_1 : find_max_entail_wit_9_1.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_9_2_split_goal_1 : find_max_entail_wit_9_2_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_2 : find_max_entail_wit_9_2.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_10 : find_max_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_11_split_goal_1 : find_max_entail_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11_split_goal_2 : find_max_entail_wit_11_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11_split_goal_3 : find_max_entail_wit_11_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11_split_goal_4 : find_max_entail_wit_11_split_goal_4.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11_split_goal_spatial : find_max_entail_wit_11_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_12_1_split_goal_1 : find_max_entail_wit_12_1_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_12_1_split_goal_spatial : find_max_entail_wit_12_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_12_1 : find_max_entail_wit_12_1.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_12_2_split_goal_1 : find_max_entail_wit_12_2_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_12_2_split_goal_spatial : find_max_entail_wit_12_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_12_2 : find_max_entail_wit_12_2.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_13_1_split_goal_1 : find_max_entail_wit_13_1_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_1 : find_max_entail_wit_13_1.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_13_2_split_goal_1 : find_max_entail_wit_13_2_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_2 : find_max_entail_wit_13_2.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_13_4_split_goal_1 : find_max_entail_wit_13_4_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_4 : find_max_entail_wit_13_4.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_14_split_goal_1 : find_max_entail_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_14_split_goal_2 : find_max_entail_wit_14_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_14_split_goal_3 : find_max_entail_wit_14_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_14_split_goal_4 : find_max_entail_wit_14_split_goal_4.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_14_split_goal_5 : find_max_entail_wit_14_split_goal_5.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_14 : find_max_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_find_max_return_wit_1 : find_max_return_wit_1.
Proof. Admitted. 

