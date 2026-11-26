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
From SimpleC.EE.CAV.verify_20260703_17121527255_p103_rounded_avg Require Import p103_rounded_avg_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p103_rounded_avg.
Require Import base_conversion_lib.
Local Open Scope sac.

Lemma proof_of_p103_rounded_avg_safety_wit_16 : p103_rounded_avg_safety_wit_16.
Proof.
  unfold p103_rounded_avg_safety_wit_16.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  unfold binary_count_state, base_count_state, base_digits_pos, avg_103 in *.
  simpl in *.
  lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_20 : p103_rounded_avg_safety_wit_20.
Proof.
  unfold p103_rounded_avg_safety_wit_20.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  unfold binary_count_state, base_count_state, base_digits_pos, avg_103 in *.
  simpl in *.
  lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_24 : p103_rounded_avg_safety_wit_24.
Proof.
  unfold p103_rounded_avg_safety_wit_24.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_28 : p103_rounded_avg_safety_wit_28.
Proof.
  unfold p103_rounded_avg_safety_wit_28.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Proof.
  unfold p103_rounded_avg_entail_wit_1.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  unfold avg_103.
  int_auto.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Proof.
  unfold p103_rounded_avg_entail_wit_2.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_3 : p103_rounded_avg_entail_wit_3.
Proof.
  unfold p103_rounded_avg_entail_wit_3.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Proof.
  unfold p103_rounded_avg_entail_wit_4.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_5 : p103_rounded_avg_entail_wit_5.
Proof.
  unfold p103_rounded_avg_entail_wit_5.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_6 : p103_rounded_avg_entail_wit_6.
Proof.
  unfold p103_rounded_avg_entail_wit_6.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
Qed.

Lemma proof_of_p103_rounded_avg_return_wit_1 : p103_rounded_avg_return_wit_1.
Proof.
  unfold p103_rounded_avg_return_wit_1.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
Qed.

Lemma proof_of_p103_rounded_avg_return_wit_2 : p103_rounded_avg_return_wit_2.
Proof.
  unfold p103_rounded_avg_return_wit_2.
  intros.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
  int_auto.
Qed.
