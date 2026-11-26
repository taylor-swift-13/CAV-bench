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
From SimpleC.EE.CAV.verify_20260717_142908467_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.verify_20260717_142908467_p092_any_int Require Import p092_any_int_proof_auto.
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
  entailer!.
  all: unfold problem_92_pre_z in PreH4; nia.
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
  entailer!.
  all: unfold problem_92_pre_z in PreH5; nia.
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
  entailer!.
  all: unfold problem_92_pre_z in PreH6; nia.
Qed.

Lemma proof_of_any_int_return_wit_1_split_goal_1 : any_int_return_wit_1_split_goal_1.
Proof.
  unfold any_int_return_wit_1_split_goal_1.
  intros.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [nia|].
  intros Hmath.
  destruct Hmath as [_ [_ [_ [Hsum | [Hsum | Hsum]]]]]; nia.
Qed.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [nia|].
  intros Hmath.
  destruct Hmath as [_ [_ [_ [Hsum | [Hsum | Hsum]]]]]; nia.
Qed.

Lemma proof_of_any_int_return_wit_2_split_goal_1 : any_int_return_wit_2_split_goal_1.
Proof.
  unfold any_int_return_wit_2_split_goal_1.
  intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  repeat split; nia.
Qed.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  repeat split; nia.
Qed.

Lemma proof_of_any_int_return_wit_3_split_goal_1 : any_int_return_wit_3_split_goal_1.
Proof.
  unfold any_int_return_wit_3_split_goal_1.
  intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  repeat split; nia.
Qed.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  repeat split; nia.
Qed.

Lemma proof_of_any_int_return_wit_4_split_goal_1 : any_int_return_wit_4_split_goal_1.
Proof.
  unfold any_int_return_wit_4_split_goal_1.
  intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  repeat split; nia.
Qed.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  left.
  repeat split; nia.
Qed.

Lemma proof_of_any_int_return_wit_5_split_goal_1 : any_int_return_wit_5_split_goal_1.
Proof.
  unfold any_int_return_wit_5_split_goal_1.
  intros.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [nia|].
  intros Hmath.
  destruct Hmath as [_ [_ [Hc _]]].
  nia.
Qed.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [nia|].
  intros Hmath.
  destruct Hmath as [_ [_ [Hc _]]].
  nia.
Qed.

Lemma proof_of_any_int_return_wit_6_split_goal_1 : any_int_return_wit_6_split_goal_1.
Proof.
  unfold any_int_return_wit_6_split_goal_1.
  intros.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [nia|].
  intros Hmath.
  destruct Hmath as [_ [Hb [_ _]]].
  nia.
Qed.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [nia|].
  intros Hmath.
  destruct Hmath as [_ [Hb [_ _]]].
  nia.
Qed.

Lemma proof_of_any_int_return_wit_7_split_goal_1 : any_int_return_wit_7_split_goal_1.
Proof.
  unfold any_int_return_wit_7_split_goal_1.
  intros.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [nia|].
  intros Hmath.
  destruct Hmath as [Ha [_ [_ _]]].
  nia.
Qed.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split; [nia|].
  intros Hmath.
  destruct Hmath as [Ha [_ [_ _]]].
  nia.
Qed.
