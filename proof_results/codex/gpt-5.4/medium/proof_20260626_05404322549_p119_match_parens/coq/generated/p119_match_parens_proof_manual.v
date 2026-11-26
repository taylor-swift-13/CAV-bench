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
From SimpleC.EE.CAV.proof_20260626_05404322549_p119_match_parens Require Import p119_match_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p119_match_parens.
Local Open Scope sac.

Declare Module GoalVC :
  SimpleC.EE.CAV.proof_20260626_05404322549_p119_match_parens.p119_match_parens_goal.VC_Correct.

Lemma proof_of_p119_match_parens_entail_wit_1 : p119_match_parens_entail_wit_1.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_1. Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_1 : p119_match_parens_entail_wit_2_1.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_2_1. Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_2 : p119_match_parens_entail_wit_2_2.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_2_2. Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_3 : p119_match_parens_entail_wit_2_3.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_2_3. Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_4 : p119_match_parens_entail_wit_2_4.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_2_4. Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_5 : p119_match_parens_entail_wit_2_5.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_2_5. Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_6 : p119_match_parens_entail_wit_2_6.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_2_6. Qed.

Lemma proof_of_p119_match_parens_entail_wit_3 : p119_match_parens_entail_wit_3.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_3. Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_1 : p119_match_parens_entail_wit_4_1.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_4_1. Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_2 : p119_match_parens_entail_wit_4_2.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_4_2. Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_3 : p119_match_parens_entail_wit_4_3.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_4_3. Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_4 : p119_match_parens_entail_wit_4_4.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_4_4. Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_5 : p119_match_parens_entail_wit_4_5.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_4_5. Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_6 : p119_match_parens_entail_wit_4_6.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_4_6. Qed.

Lemma proof_of_p119_match_parens_entail_wit_5 : p119_match_parens_entail_wit_5.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_5. Qed.

Lemma proof_of_p119_match_parens_entail_wit_6 : p119_match_parens_entail_wit_6.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_6. Qed.

Lemma proof_of_p119_match_parens_entail_wit_7_1 : p119_match_parens_entail_wit_7_1.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_7_1. Qed.

Lemma proof_of_p119_match_parens_entail_wit_7_2 : p119_match_parens_entail_wit_7_2.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_7_2. Qed.

Lemma proof_of_p119_match_parens_entail_wit_7_3 : p119_match_parens_entail_wit_7_3.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_7_3. Qed.

Lemma proof_of_p119_match_parens_entail_wit_7_4 : p119_match_parens_entail_wit_7_4.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_7_4. Qed.

Lemma proof_of_p119_match_parens_entail_wit_7_5 : p119_match_parens_entail_wit_7_5.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_7_5. Qed.

Lemma proof_of_p119_match_parens_entail_wit_7_6 : p119_match_parens_entail_wit_7_6.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_7_6. Qed.

Lemma proof_of_p119_match_parens_entail_wit_8 : p119_match_parens_entail_wit_8.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_8. Qed.

Lemma proof_of_p119_match_parens_entail_wit_9_1 : p119_match_parens_entail_wit_9_1.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_9_1. Qed.

Lemma proof_of_p119_match_parens_entail_wit_9_2 : p119_match_parens_entail_wit_9_2.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_9_2. Qed.

Lemma proof_of_p119_match_parens_entail_wit_9_3 : p119_match_parens_entail_wit_9_3.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_9_3. Qed.

Lemma proof_of_p119_match_parens_entail_wit_9_4 : p119_match_parens_entail_wit_9_4.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_9_4. Qed.

Lemma proof_of_p119_match_parens_entail_wit_9_5 : p119_match_parens_entail_wit_9_5.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_9_5. Qed.

Lemma proof_of_p119_match_parens_entail_wit_9_6 : p119_match_parens_entail_wit_9_6.
Proof. exact GoalVC.proof_of_p119_match_parens_entail_wit_9_6. Qed.

Lemma proof_of_p119_match_parens_return_wit_1 : p119_match_parens_return_wit_1.
Proof. exact GoalVC.proof_of_p119_match_parens_return_wit_1. Qed.

Lemma proof_of_p119_match_parens_return_wit_2 : p119_match_parens_return_wit_2.
Proof. exact GoalVC.proof_of_p119_match_parens_return_wit_2. Qed.

Lemma proof_of_p119_match_parens_return_wit_3 : p119_match_parens_return_wit_3.
Proof. exact GoalVC.proof_of_p119_match_parens_return_wit_3. Qed.

Lemma proof_of_p119_match_parens_return_wit_4 : p119_match_parens_return_wit_4.
Proof. exact GoalVC.proof_of_p119_match_parens_return_wit_4. Qed.
