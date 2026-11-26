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
From SimpleC.EE.CAV.verify_20260713_0549353305_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
From SimpleC.EE.CAV.verify_20260713_0549353305_p059_largest_prime_factor Require Import p059_largest_prime_factor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260713_0549353305_p059_largest_prime_factor.p059_largest_prime_factor_lib.
Local Open Scope sac.

Lemma proof_of_p059_largest_prime_factor_safety_wit_6_split_goal_1 : p059_largest_prime_factor_safety_wit_6_split_goal_1.
Proof. pre_process. lia. Qed.

Lemma proof_of_p059_largest_prime_factor_safety_wit_6_split_goal_2 : p059_largest_prime_factor_safety_wit_6_split_goal_2.
Proof. pre_process. lia. Qed.

Lemma proof_of_p059_largest_prime_factor_safety_wit_6 : p059_largest_prime_factor_safety_wit_6.
Proof. left. pre_process. entailer!. lia. Qed.

Lemma proof_of_p059_largest_prime_factor_safety_wit_7_split_goal_1 : p059_largest_prime_factor_safety_wit_7_split_goal_1.
Proof. pre_process. lia. Qed.

Lemma proof_of_p059_largest_prime_factor_safety_wit_7_split_goal_2 : p059_largest_prime_factor_safety_wit_7_split_goal_2.
Proof. pre_process. lia. Qed.

Lemma proof_of_p059_largest_prime_factor_safety_wit_7 : p059_largest_prime_factor_safety_wit_7.
Proof. left. pre_process. entailer!. lia. Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_1_split_goal_1 : p059_largest_prime_factor_entail_wit_1_split_goal_1.
Proof. pre_process. apply outer_inv_init. lia. Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_1 : p059_largest_prime_factor_entail_wit_1.
Proof. left. pre_process. entailer!. apply outer_inv_init. lia. Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_2_split_goal_1 : p059_largest_prime_factor_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  destruct (outer_inv_to_inner_inv n_pre n i) as [_ Hinner]; try lia; auto.
Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_2_split_goal_2 : p059_largest_prime_factor_entail_wit_2_split_goal_2.
Proof. pre_process. nia. Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_2 : p059_largest_prime_factor_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  - destruct (outer_inv_to_inner_inv n_pre n i) as [_ Hinner]; try lia; auto.
  - destruct (outer_inv_to_inner_inv n_pre n i) as [Hin _]; try lia; auto.
Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_3_split_goal_1 : p059_largest_prime_factor_entail_wit_3_split_goal_1.
Proof.
  pre_process.
  apply inner_inv_division; try lia.
  split; assumption.
Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_3_split_goal_2 : p059_largest_prime_factor_entail_wit_3_split_goal_2.
Proof. pre_process. nia. Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_3_split_goal_3 : p059_largest_prime_factor_entail_wit_3_split_goal_3.
Proof. pre_process. nia. Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_3_split_goal_4 : p059_largest_prime_factor_entail_wit_3_split_goal_4.
Proof. pre_process. nia. Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_3 : p059_largest_prime_factor_entail_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  - apply inner_inv_division; try lia. split; assumption.
  - nia.
  - nia.
  - nia.
Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_4_1_split_goal_1 : p059_largest_prime_factor_entail_wit_4_1_split_goal_1.
Proof.
  pre_process.
  apply inner_inv_to_outer_inv_notdiv; try lia.
  split; assumption.
Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_4_1 : p059_largest_prime_factor_entail_wit_4_1.
Proof.
  left.
  pre_process.
  entailer!.
  apply inner_inv_to_outer_inv_notdiv; try lia.
  split; assumption.
Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_4_2_split_goal_1 : p059_largest_prime_factor_entail_wit_4_2_split_goal_1.
Proof.
  pre_process.
  apply inner_inv_to_outer_inv_eq; try lia.
  split; assumption.
Qed.

Lemma proof_of_p059_largest_prime_factor_entail_wit_4_2 : p059_largest_prime_factor_entail_wit_4_2.
Proof.
  left.
  pre_process.
  entailer!.
  apply inner_inv_to_outer_inv_eq; try lia.
  split; assumption.
Qed.

Lemma proof_of_p059_largest_prime_factor_return_wit_1_split_goal_1 : p059_largest_prime_factor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  apply outer_inv_finish; try lia; auto.
Qed.

Lemma proof_of_p059_largest_prime_factor_return_wit_1 : p059_largest_prime_factor_return_wit_1.
Proof. left. pre_process. entailer!. apply outer_inv_finish; try lia; auto. Qed.
