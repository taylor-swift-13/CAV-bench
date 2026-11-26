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
From SimpleC.EE.CAV.verify_20260718_03545525968_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.verify_20260718_03545525968_p092_any_int Require Import p092_any_int_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p092_any_int.
Local Open Scope sac.

Lemma proof_of_any_int_safety_wit_7_split_goal_1 : any_int_safety_wit_7_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_92_pre_z in PreH4.
  nia.
Qed.

Lemma proof_of_any_int_safety_wit_7_split_goal_2 : any_int_safety_wit_7_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_92_pre_z in PreH4.
  nia.
Qed.

Lemma proof_of_any_int_safety_wit_7 : any_int_safety_wit_7.
Proof.
  left.
  pre_process.
  split_pures;
    entailer!;
    unfold problem_92_pre_z in PreH4;
    nia.
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_1 : any_int_safety_wit_8_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_92_pre_z in PreH5.
  nia.
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_2 : any_int_safety_wit_8_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_92_pre_z in PreH5.
  nia.
Qed.

Lemma proof_of_any_int_safety_wit_8 : any_int_safety_wit_8.
Proof.
  left.
  pre_process.
  split_pures;
    entailer!;
    unfold problem_92_pre_z in PreH5;
    nia.
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_1 : any_int_safety_wit_9_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_92_pre_z in PreH6.
  nia.
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_2 : any_int_safety_wit_9_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_92_pre_z in PreH6.
  nia.
Qed.

Lemma proof_of_any_int_safety_wit_9 : any_int_safety_wit_9.
Proof.
  left.
  pre_process.
  split_pures;
    entailer!;
    unfold problem_92_pre_z in PreH6;
    nia.
Qed.

Lemma proof_of_any_int_return_wit_1_split_goal_1 : any_int_return_wit_1_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  right.
  split; [reflexivity |].
  intros [Ha [Hb [Hc [Hab | [Hba | Hcab]]]]].
  all: congruence.
Qed.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  aggressive_pre_process.
  exact (proof_of_any_int_return_wit_1_split_goal_1
    c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7).
Qed.

Lemma proof_of_any_int_return_wit_2_split_goal_1 : any_int_return_wit_2_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  split; [reflexivity |].
  destruct PreH6 as [Ha [Hb [Hc _]]].
  assert (a_is_int_pre = 1) by nia.
  assert (b_is_int_pre = 1) by nia.
  assert (c_is_int_pre = 1) by nia.
  repeat split; auto.
Qed.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  aggressive_pre_process.
  exact (proof_of_any_int_return_wit_2_split_goal_1
    c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6).
Qed.

Lemma proof_of_any_int_return_wit_3_split_goal_1 : any_int_return_wit_3_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  split; [reflexivity |].
  destruct PreH5 as [Ha [Hb [Hc _]]].
  assert (a_is_int_pre = 1) by nia.
  assert (b_is_int_pre = 1) by nia.
  assert (c_is_int_pre = 1) by nia.
  repeat split; auto.
Qed.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  aggressive_pre_process.
  exact (proof_of_any_int_return_wit_3_split_goal_1
    c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
    PreH1 PreH2 PreH3 PreH4 PreH5).
Qed.

Lemma proof_of_any_int_return_wit_4_split_goal_1 : any_int_return_wit_4_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  split; [reflexivity |].
  destruct PreH7 as [Ha [Hb [Hc _]]].
  assert (a_is_int_pre = 1) by nia.
  assert (b_is_int_pre = 1) by nia.
  assert (c_is_int_pre = 1) by nia.
  repeat split; auto.
Qed.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  aggressive_pre_process.
  exact (proof_of_any_int_return_wit_4_split_goal_1
    c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7).
Qed.

Lemma proof_of_any_int_return_wit_5_split_goal_1 : any_int_return_wit_5_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  right.
  split; [reflexivity |].
  intros [Ha [Hb [Hc Hsum]]].
  congruence.
Qed.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  aggressive_pre_process.
  exact (proof_of_any_int_return_wit_5_split_goal_1
    c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
    PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_any_int_return_wit_6_split_goal_1 : any_int_return_wit_6_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  right.
  split; [reflexivity |].
  intros [Ha [Hb [Hc Hsum]]].
  congruence.
Qed.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  aggressive_pre_process.
  exact (proof_of_any_int_return_wit_6_split_goal_1
    c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
    PreH1 PreH2 PreH3).
Qed.

Lemma proof_of_any_int_return_wit_7_split_goal_1 : any_int_return_wit_7_split_goal_1.
Proof.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  right.
  split; [reflexivity |].
  intros [Ha [Hb [Hc Hsum]]].
  congruence.
Qed.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  aggressive_pre_process.
  exact (proof_of_any_int_return_wit_7_split_goal_1
    c_is_int_pre b_is_int_pre a_is_int_pre c_pre b_pre a_pre
    PreH1 PreH2).
Qed.
