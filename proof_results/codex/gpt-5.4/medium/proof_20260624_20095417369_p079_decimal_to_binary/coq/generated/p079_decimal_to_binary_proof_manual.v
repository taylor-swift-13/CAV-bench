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
From SimpleC.EE.CAV.proof_20260624_20095417369_p079_decimal_to_binary Require Import p079_decimal_to_binary_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p079_decimal_to_binary.
Local Open Scope sac.

Lemma proof_of_p079_decimal_to_binary_safety_wit_24 : p079_decimal_to_binary_safety_wit_24.
Proof.
  pre_process.
  unfold binary_count_state, base_count_state in *.
  lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_31 : p079_decimal_to_binary_safety_wit_31.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_36 : p079_decimal_to_binary_safety_wit_36.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_39 : p079_decimal_to_binary_safety_wit_39.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_42 : p079_decimal_to_binary_safety_wit_42.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_45 : p079_decimal_to_binary_safety_wit_45.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength out (total + 5) (app out_l (cons 0 nil))).
  Intros_p Hlen.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
  lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_safety_wit_52 : p079_decimal_to_binary_safety_wit_52.
Proof.
  pre_process.
  assert (Hmod : 0 <= num mod 2 < 2) by (apply Z_mod_lt; lia).
  lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_entail_wit_1 : p079_decimal_to_binary_entail_wit_1.
Proof.
  pre_process.
  unfold binary_count_state, base_count_state in *.
  split_pures; lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_entail_wit_2 : p079_decimal_to_binary_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_3 : p079_decimal_to_binary_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_4 : p079_decimal_to_binary_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_5 : p079_decimal_to_binary_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_6 : p079_decimal_to_binary_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_7 : p079_decimal_to_binary_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_8 : p079_decimal_to_binary_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_9 : p079_decimal_to_binary_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_10 : p079_decimal_to_binary_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_entail_wit_11 : p079_decimal_to_binary_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_return_wit_1 : p079_decimal_to_binary_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p079_decimal_to_binary_return_wit_2 : p079_decimal_to_binary_return_wit_2.
Proof. Admitted. 
