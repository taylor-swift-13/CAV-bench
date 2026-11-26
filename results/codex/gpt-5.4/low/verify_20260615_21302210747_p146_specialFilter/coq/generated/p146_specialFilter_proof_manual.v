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
From SimpleC.EE.CAV.verify_20260615_21302210747_p146_specialFilter Require Import p146_specialFilter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p146_specialFilter.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - dump_pre_spatial.
    repeat split; try lia; try assumption.
    unfold special_filter_prefix.
    split; [lia|].
    rewrite Positional.Zsublist_nil by lia.
    reflexivity.
Qed.
