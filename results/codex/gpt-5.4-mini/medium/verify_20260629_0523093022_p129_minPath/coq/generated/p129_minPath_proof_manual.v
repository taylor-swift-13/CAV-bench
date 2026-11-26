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
From SimpleC.EE.CAV.verify_20260629_0523093022_p129_minPath Require Import p129_minPath_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof.
  left.
  intros.
  pre_process.
Qed.

Lemma proof_of_minPath_safety_wit_50 : minPath_safety_wit_50.
Proof.
  left.
  intros.
  pre_process.
  try entailer!.
  change (y + 1 <= 2147483647).
  assert (Znth x rows nil = Znth x rows __default__List_Z) as Hznth
    by (apply Znth_indep; rewrite PreH11; split; lia).
  rewrite Hznth in PreH6.
  assert (Zlength (Znth x rows __default__List_Z) = n_pre) as Hlen
    by (apply PreH12; split; lia).
  rewrite Hlen in PreH6.
  lia.
Qed.

Lemma proof_of_minPath_safety_wit_52 : minPath_safety_wit_52.
Proof.
  left.
  intros.
  pre_process.
  try entailer!.
  change (y + 1 <= 2147483647).
  assert (Znth x rows nil = Znth x rows __default__List_Z) as Hznth
    by (apply Znth_indep; rewrite PreH12; split; lia).
  rewrite Hznth in PreH7.
  assert (Zlength (Znth x rows __default__List_Z) = n_pre) as Hlen
    by (apply PreH13; split; lia).
  rewrite Hlen in PreH7.
  lia.
Qed.
