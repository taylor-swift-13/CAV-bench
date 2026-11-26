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
From SimpleC.EE.CAV.verify_20260624_105404v_p065_circular_shift Require Import p065_circular_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p065_circular_shift.
Local Open Scope sac.

Lemma proof_of_p065_circular_shift_safety_wit_17 : p065_circular_shift_safety_wit_17.
Proof.
  pre_process.
  unfold DecimalCharsOfNonneg in H0.
  lia.
Qed.

Lemma proof_of_p065_circular_shift_safety_wit_27 : p065_circular_shift_safety_wit_27.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p065_circular_shift_safety_wit_41 : p065_circular_shift_safety_wit_41.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p065_circular_shift_safety_wit_42 : p065_circular_shift_safety_wit_42.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_3 : p065_circular_shift_entail_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_4 : p065_circular_shift_entail_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_5 : p065_circular_shift_entail_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_6 : p065_circular_shift_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_7 : p065_circular_shift_entail_wit_7.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_8 : p065_circular_shift_entail_wit_8.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_10 : p065_circular_shift_entail_wit_10.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_12 : p065_circular_shift_entail_wit_12.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_13 : p065_circular_shift_entail_wit_13.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_14 : p065_circular_shift_entail_wit_14.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_15 : p065_circular_shift_entail_wit_15.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_16_1 : p065_circular_shift_entail_wit_16_1.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_17 : p065_circular_shift_entail_wit_17.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_18 : p065_circular_shift_entail_wit_18.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_19 : p065_circular_shift_entail_wit_19.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_20 : p065_circular_shift_entail_wit_20.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_21_1 : p065_circular_shift_entail_wit_21_1.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_22 : p065_circular_shift_entail_wit_22.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_23 : p065_circular_shift_entail_wit_23.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_24_1 : p065_circular_shift_entail_wit_24_1.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_24_2 : p065_circular_shift_entail_wit_24_2.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_return_wit_1 : p065_circular_shift_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_return_wit_2 : p065_circular_shift_return_wit_2.
Proof. pre_process. Qed.
