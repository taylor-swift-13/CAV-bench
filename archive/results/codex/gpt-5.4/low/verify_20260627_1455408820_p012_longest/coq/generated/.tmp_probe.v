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
From SimpleC.EE.CAV.verify_20260627_1455408820_p012_longest Require Import p012_longest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
Require Import p012_longest.
Local Open Scope sac.
Goal longest_entail_wit_4_split_goal_spatial.
Proof.
  pre_process.
  pose proof (rows_well_formed_12_row rows strings_size_pre i PreH6 ltac:(lia)) as Hrow.
  destruct Hrow as [Hcstr [_ [_ Hlen]]].
  rewrite <- Hlen.
  rewrite <- Hcstr.
  sepcon_assoc_change.
  Show.
Abort.
