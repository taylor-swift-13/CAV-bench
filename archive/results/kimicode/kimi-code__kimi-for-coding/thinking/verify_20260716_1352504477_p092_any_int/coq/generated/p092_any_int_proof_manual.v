Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260716_1352504477_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.verify_20260716_1352504477_p092_any_int Require Import p092_any_int_proof_auto.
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
  unfold any_int_safety_wit_7_split_goal_1. intros. pre_process.
  unfold problem_92_pre_z in *. dump_pre_spatial. lia.
Qed.

Lemma proof_of_any_int_safety_wit_7_split_goal_2 : any_int_safety_wit_7_split_goal_2.
Proof.
  unfold any_int_safety_wit_7_split_goal_2. intros. pre_process.
  unfold problem_92_pre_z in *. dump_pre_spatial. lia.
Qed.

Lemma proof_of_any_int_safety_wit_7 : any_int_safety_wit_7.
Proof.
  pre_process. entailer!. all: unfold problem_92_pre_z in *; lia.
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_1 : any_int_safety_wit_8_split_goal_1.
Proof.
  unfold any_int_safety_wit_8_split_goal_1. intros. pre_process.
  unfold problem_92_pre_z in *. dump_pre_spatial. lia.
Qed.

Lemma proof_of_any_int_safety_wit_8_split_goal_2 : any_int_safety_wit_8_split_goal_2.
Proof.
  unfold any_int_safety_wit_8_split_goal_2. intros. pre_process.
  unfold problem_92_pre_z in *. dump_pre_spatial. lia.
Qed.

Lemma proof_of_any_int_safety_wit_8 : any_int_safety_wit_8.
Proof.
  pre_process. entailer!. all: unfold problem_92_pre_z in *; lia.
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_1 : any_int_safety_wit_9_split_goal_1.
Proof.
  unfold any_int_safety_wit_9_split_goal_1. intros. pre_process.
  unfold problem_92_pre_z in *. dump_pre_spatial. lia.
Qed.

Lemma proof_of_any_int_safety_wit_9_split_goal_2 : any_int_safety_wit_9_split_goal_2.
Proof.
  unfold any_int_safety_wit_9_split_goal_2. intros. pre_process.
  unfold problem_92_pre_z in *. dump_pre_spatial. lia.
Qed.

Lemma proof_of_any_int_safety_wit_9 : any_int_safety_wit_9.
Proof.
  pre_process. entailer!. all: unfold problem_92_pre_z in *; lia.
Qed.

Lemma proof_of_any_int_return_wit_1_split_goal_1 : any_int_return_wit_1_split_goal_1.
Proof.
  unfold any_int_return_wit_1_split_goal_1. intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct PreH7 as [Ha [Hb [Hc _]]].
  assert (Ha1 : a_is_int_pre = 1) by (destruct Ha; [contradiction | auto]).
  assert (Hb1 : b_is_int_pre = 1) by (destruct Hb; [contradiction | auto]).
  assert (Hc1 : c_is_int_pre = 1) by (destruct Hc; [contradiction | auto]).
  right. split; [reflexivity |].
  intro Hm. destruct Hm as [_ [_ [_ Hm]]].
  destruct Hm as [Hm | [Hm | Hm]]; contradiction.
Qed.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  pre_process. entailer!. apply proof_of_any_int_return_wit_1_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_2_split_goal_1 : any_int_return_wit_2_split_goal_1.
Proof.
  unfold any_int_return_wit_2_split_goal_1. intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct PreH6 as [Ha [Hb [Hc _]]].
  assert (Ha1 : a_is_int_pre = 1) by (destruct Ha; [contradiction | auto]).
  assert (Hb1 : b_is_int_pre = 1) by (destruct Hb; [contradiction | auto]).
  assert (Hc1 : c_is_int_pre = 1) by (destruct Hc; [contradiction | auto]).
  left. split; [reflexivity |].
  repeat split; auto.
Qed.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  pre_process. entailer!. apply proof_of_any_int_return_wit_2_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_3_split_goal_1 : any_int_return_wit_3_split_goal_1.
Proof.
  unfold any_int_return_wit_3_split_goal_1. intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct PreH5 as [Ha [Hb [Hc _]]].
  assert (Ha1 : a_is_int_pre = 1) by (destruct Ha; [contradiction | auto]).
  assert (Hb1 : b_is_int_pre = 1) by (destruct Hb; [contradiction | auto]).
  assert (Hc1 : c_is_int_pre = 1) by (destruct Hc; [contradiction | auto]).
  left. split; [reflexivity |].
  repeat split; auto.
Qed.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  pre_process. entailer!. apply proof_of_any_int_return_wit_3_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_4_split_goal_1 : any_int_return_wit_4_split_goal_1.
Proof.
  unfold any_int_return_wit_4_split_goal_1. intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct PreH7 as [Ha [Hb [Hc _]]].
  assert (Ha1 : a_is_int_pre = 1) by (destruct Ha; [contradiction | auto]).
  assert (Hb1 : b_is_int_pre = 1) by (destruct Hb; [contradiction | auto]).
  assert (Hc1 : c_is_int_pre = 1) by (destruct Hc; [contradiction | auto]).
  left. split; [reflexivity |].
  repeat split; auto.
Qed.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  pre_process. entailer!. apply proof_of_any_int_return_wit_4_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_5_split_goal_1 : any_int_return_wit_5_split_goal_1.
Proof.
  unfold any_int_return_wit_5_split_goal_1. intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct PreH4 as [Ha [Hb [Hc _]]].
  right. split; [reflexivity |].
  intro Hm. destruct Hm as [_ [_ [Hm _]]].
  rewrite PreH1 in Hm. discriminate Hm.
Qed.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  pre_process. entailer!. apply proof_of_any_int_return_wit_5_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_6_split_goal_1 : any_int_return_wit_6_split_goal_1.
Proof.
  unfold any_int_return_wit_6_split_goal_1. intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct PreH3 as [Ha [Hb [Hc _]]].
  right. split; [reflexivity |].
  intro Hm. destruct Hm as [_ [Hm _]].
  rewrite PreH1 in Hm. discriminate Hm.
Qed.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  pre_process. entailer!. apply proof_of_any_int_return_wit_6_split_goal_1; auto.
Qed.

Lemma proof_of_any_int_return_wit_7_split_goal_1 : any_int_return_wit_7_split_goal_1.
Proof.
  unfold any_int_return_wit_7_split_goal_1. intros.
  unfold problem_92_spec_z, problem_92_math_z, problem_92_pre_z in *.
  destruct PreH2 as [Ha [Hb [Hc _]]].
  right. split; [reflexivity |].
  intro Hm. destruct Hm as [Hm _].
  rewrite PreH1 in Hm. discriminate Hm.
Qed.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  pre_process. entailer!. apply proof_of_any_int_return_wit_7_split_goal_1; auto.
Qed.
