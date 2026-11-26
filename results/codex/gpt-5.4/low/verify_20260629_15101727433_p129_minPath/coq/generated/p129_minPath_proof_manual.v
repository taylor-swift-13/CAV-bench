Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260629_15101727433_p129_minPath Require Import p129_minPath_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p129_minPath.

Local Open Scope Z_scope.
Import naive_C_Rules.

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof.
  right.
  intros.
  pre_process.
Qed.

Ltac solve_left_generated :=
  solve [ left; intros; pre_process
        | intros; pre_process ].

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  left.
  intros.
  repeat (split_pure_spatial || split_pures).
  - repeat cancel.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - auto.
  - unfold find_one_scan_state_129, one_pos_z_129; simpl; auto; lia.
Qed.

Lemma proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_3 : minPath_entail_wit_3.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_9 : minPath_entail_wit_9.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_10_1 : minPath_entail_wit_10_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_10_2 : minPath_entail_wit_10_2.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_12 : minPath_entail_wit_12.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_14_1 : minPath_entail_wit_14_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_15 : minPath_entail_wit_15.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_16_1 : minPath_entail_wit_16_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_16_2 : minPath_entail_wit_16_2.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_17_1 : minPath_entail_wit_17_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_19_1 : minPath_entail_wit_19_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_19_2 : minPath_entail_wit_19_2.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_20_1 : minPath_entail_wit_20_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_20_2 : minPath_entail_wit_20_2.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_21 : minPath_entail_wit_21.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_22_1 : minPath_entail_wit_22_1.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_entail_wit_22_2 : minPath_entail_wit_22_2.
Proof. solve_left_generated. Qed.

Lemma proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Proof. solve_left_generated. Qed.
